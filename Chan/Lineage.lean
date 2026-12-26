module

public import Chan.Heir

/-! **The link between a growth cell and its sender lasts**, and the cell is a sender itself after one upper period.
Each of the two cells acts on a view of the other which is up to one upper period old; the march test of each one keeps the
link with the other as it was read, and the other cannot have moved in between without having read this one. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false

section call
variable {s : Level} [Wide s] {i : Input (Control.S s)} {d : Control.D s} {k : Bool}

theorem _root_.Gacs.Paper.SteadyBirth.Obeys.editC (o : Obeys i d) : d.kind = (edit' i).kind := by
  rw [o.kind]; unfold edit'; split <;> rfl

/-- An occupied output under the law has the fields of the real update, apart from the result bits. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.as_updateC (o : Obeys i d) (nv : d.kind ≠ .vac) :
    d.core = (update' i).core ∧ d.kind = (update' i).kind ∧ d.death = (update' i).death ∧ d.depth = (update' i).depth ∧
      d.dying = (update' i).dying ∧ d.wish = (update' i).wish ∧ d.marchWait = (update' i).marchWait := by
  have ne : (edit' i).kind ≠ .vac := by rw [←o.editC]; exact nv
  obtain ⟨v,e⟩ := o.full nv
  rw [e,update_full ne]
  unfold put
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem _root_.Gacs.Paper.SteadyBirth.Obeys.readyC (o : Obeys i d) (b : Bool) (r : Ready (b,update' i) k) : Ready (b,d) k := by
  have nv : d.kind ≠ .vac := by rw [o.editC,←update_kind]; exact r.live.1
  have ne : (edit' i).kind ≠ .vac := by rw [←o.editC]; exact nv
  obtain ⟨_,kd,_⟩ := o.as_updateC nv
  have er : d.repair = (update' i).repair := by
    obtain ⟨v,e⟩ := o.full nv
    rw [e,update_full ne]
    unfold put
    split <;> rfl
  have e : Control.actor (b,d) = Control.actor (b,update' i) := congrArg (fun x : Repair s => x.toActor) er
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change d.kind.live; rw [kd]; exact r.live
  · rw [e]; exact r.fit
  · rw [e]; exact r.inner
  · rw [e]; exact r.wish
  · rw [e]; exact r.low
  · rw [e]; exact r.high
  · rw [e]; exact r.deep
  · rw [e]; exact r.gives

/-- An arm cell keeps its logical colour. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.ink_stepC (o : Obeys i d) (l : i.center.2.kind.live) (lv : d.kind.live) (arm : Thirteen.along d.kind) :
    d.core.val.dominant = i.center.2.core.val.dominant := by
  have nm : d.kind ≠ .member := fun h => member_off_arm (h ▸ arm)
  have ng : d.kind ≠ .germ := fun h => germ_off_arm (h ▸ arm)
  obtain ⟨c,kd,_⟩ := o.as_updateC lv.1
  rw [kd] at lv nm ng
  rw [c]
  rw [live_full l] at lv nm ng ⊢
  cases t : timerOut i with
  | none =>
    have q : living i = retired i i.center.2.death := by unfold living; rw [t]
    rw [q] at lv
    exact (lv.2 rfl).elim
  | some w =>
    by_cases en : ending i
    · have q : living i = finish i w := by unfold living; rw [t]; exact ite_eq_left en
      rw [q] at lv nm
      by_cases te : terminal i
      · have q' : finish i w = retired i ⟨true,w.wait⟩ := ite_eq_left te
        rw [q'] at lv
        exact (lv.2 rfl).elim
      · have q' : finish i w = ⟨finishCore i,w,i.center.2.passive,(controlStep i).1⟩ := ite_eq_right te
        rw [q'] at nm
        exact (nm rfl).elim
    · have q : living i = proceed i w := by unfold living; rw [t]; exact ite_eq_right en
      rw [q] at nm ng ⊢
      have c1 : i.center.2.kind ≠ .member := nm
      have c2 : i.center.2.sprout.kind ≠ .germ := ng
      change dominantStep i = _
      unfold dominantStep
      dsimp only
      rw [ite_eq_left c2,ite_eq_right (fun h : Control.decision i => c1 h.2.2),ite_eq_right c1]
      rfl

/-- **A live cell which stays live at a positive age** was written by the ordinary live step. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.live_stepC (o : Obeys i d) (l : i.center.2.kind.live) (lv : d.kind.live) (pos : 0 < d.core.val.age.val) :
    d.kind = i.center.2.kind ∧ d.core.val.addr = i.center.2.core.val.addr ∧ d.core.val.color = i.center.2.core.val.color ∧
      d.core.val.age = ageOut i ∧ d.marchWait = marchClock i ∧
      (i.center.2.kind ≠ .member → d.core.val.growing = i.center.2.core.val.growing) := by
  obtain ⟨c,kd,_,_,_,_,m⟩ := o.as_updateC lv.1
  rw [kd] at lv
  rw [c] at pos
  rw [kd,c,m]
  rw [live_full l] at lv pos ⊢
  cases t : timerOut i with
  | none =>
    have q : living i = retired i i.center.2.death := by unfold living; rw [t]
    rw [q] at lv
    exact (lv.2 rfl).elim
  | some w =>
    by_cases en : ending i
    · have q : living i = finish i w := by unfold living; rw [t]; exact ite_eq_left en
      rw [q] at lv pos
      by_cases te : terminal i
      · have q' : finish i w = retired i ⟨true,w.wait⟩ := ite_eq_left te
        rw [q'] at lv
        exact (lv.2 rfl).elim
      · have q' : finish i w = ⟨finishCore i,w,i.center.2.passive,(controlStep i).1⟩ := ite_eq_right te
        rw [q'] at pos
        exact absurd pos (Nat.lt_irrefl 0)
    · have q : living i = proceed i w := by unfold living; rw [t]; exact ite_eq_right en
      rw [q]
      refine ⟨rfl,rfl,rfl,rfl,?_,fun nm => ?_⟩
      · change (if continuing i (proceed i w) then (if ending i then _ else marchClock i) else _) = marchClock i
        rw [ite_eq_left ⟨l,l⟩,ite_eq_right en]
      · have nd : ¬decision i := fun h => nm h.2.2
        change (if decision i then _ else if i.center.2.kind = .member then _ else (cells i).center.growing) = _
        rw [ite_eq_right nd,ite_eq_right nm]
        rfl

/-- The age written by the live step of a cell which is not a frozen member: the old one, or one more after a passed march
test on the neighbours as read, with the march counter at one. -/
theorem age_cases (still : i.center.2.kind = .member → (cells i).center.frozen.val = 0) :
    ageOut i = (cells i).center.age ∨
      (i.center.2.marchWait.val = 1 ∧ mayMarch (cells i) ∧ ageOut i = (plus (cells i).center).age) := by
  have nm : ¬(i.center.2.kind = .member ∧ (cells i).center.frozen.val ≠ 0) := fun h => h.2 (still h.1)
  unfold ageOut
  rw [ite_eq_right nm]
  unfold movement marchStep
  dsimp only
  split
  · rename_i g
    exact .inr ⟨(fires _).mp g.1,g.2,rfl⟩
  · exact .inl rfl

/-- Two calls at least are left before the next march. -/
def lull (d : Control.D s) : ℕ := if 3 ≤ d.marchWait.val then 2 else if d.marchWait.val = 2 then 1 else 0

theorem lull_step {w v : Counter p₁} (h : w.val ≤ v.val+1) :
    (if 3 ≤ w.val then 2 else if w.val = 2 then 1 else 0) ≤ (if 3 ≤ v.val then 2 else if v.val = 2 then 1 else 0)+1 := by
  split_ifs <;> omega

theorem _root_.Gacs.Paper.SteadyBirth.Obeys.restsC (o : Obeys i d) (l : i.center.2.kind.live) (lv : d.kind.live) (pos : 0 < d.core.val.age.val) :
    lull i.center.2 ≤ lull d+1 := by
  obtain ⟨_,_,_,_,a5,_⟩ := o.live_stepC l lv pos
  unfold lull
  rw [a5]
  exact lull_step (march_spent i)

/-- One step outward from a cell on the outer side of the centre is farther from the centre. -/
theorem step_out (k : Bool) (A C : ℤ) (out : if k then C ≤ A else A ≤ C) : |A-C| < |A+sign k-C| := by
  cases k
  · have o' : A ≤ C := by simpa using out
    have e : sign false = -1 := rfl
    rw [e,abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
    omega
  · have o' : C ≤ A := by simpa using out
    have e : sign true = 1 := rfl
    rw [e,abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
    omega

/-- **One call of a growth cell with a sibling behind it**, for any output under the law. The link part needs the sibling
only; the cell is a sender after the call if moreover it is backed as an arm cell and not at the end of the arm. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.link_stepC (o : Obeys i d) (b : Bool) (g : i.center.2.kind = .channel k)
   
    (lo : 0 < i.center.2.core.val.age.val) (hi : i.center.2.core.val.age.val ≤ s.compute)
    (pair : paired (cells i) (!k))
    (calm : ∀ j, ¬Seventeen.offer (read i) j)
    (far : fair i k) (full : i.center.2.death = fresh p₁)
    (inner : (i.side (!k)).2.death.dying = false) :
    d.death = fresh p₁ ∧ d.kind = .channel k ∧ d.core.val.addr = i.center.2.core.val.addr ∧ d.core.val.color = i.center.2.core.val.color ∧
      d.core.val.growing = i.center.2.core.val.growing ∧
      (d.core.val.age = i.center.2.core.val.age ∨ (mayMarch (cells i) ∧ d.core.val.age = (plus (cells i).center).age)) ∧
      (armSupport (front i) k → ¬endCell k i.center.2.core.val.toHead → ¬channelLimit (front i).center k → d.core.val.age.val ≤ s.compute → Ready (b,d) k) := by
  have l : i.center.2.kind.live := by rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  obtain ⟨kd,ft⟩ := fresh_timer g hi (uncharged g lo hi pair calm far full)
  have lvu : (update' i).kind.live := by rw [kd]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have nv : d.kind ≠ .vac := by rw [o.editC,←update_kind]; exact lvu.1
  obtain ⟨c,kk,td,_⟩ := o.as_updateC nv
  have lv : d.kind.live := by rw [kk]; exact lvu
  have pos : 0 < d.core.val.age.val := by
    rw [c]; exact (Nat.zero_le _).trans_lt (lo.trans_le (age_step g hi lvu).1)
  obtain ⟨a1,a2,a3,a4,_,a6⟩ := o.live_stepC l lv pos
  have nm : i.center.2.kind ≠ .member := by rw [g]; exact fun h => Kind.noConfusion h
  refine ⟨td.trans ft,a1.trans g,a2,a3,a6 nm,?_,
    fun sup ne nl hi' => o.readyC b (heir b g lo hi sup ne nl calm far full inner (by rw [←c]; exact hi'))⟩
  rw [a4]
  rcases age_cases (i := i) (fun m => (nm m).elim) with e|⟨_,m,e⟩
  · exact .inl e
  · exact .inr ⟨m,e⟩

end call

section cells
variable {s : Level} [Wide s] {c a : Cell s} {k j : Bool}

theorem along_of {m : Kind} (l : m.live) (nm : m ≠ .member) (ng : m ≠ .germ) : Thirteen.along m := by
  unfold Kind.live at l
  rcases m with _|_|_|b|b|_ <;> first | (cases b <;> simp [Thirteen.along]) | simp_all

/-- The fixed part of the link of a growth cell toward k with the cell behind it. -/
structure Bond (c a : Cell s) (k : Bool) : Prop where
  kind : c.kind = .channel k
  live : a.kind.live
  body : a.kind ≠ .germ
  addr : a.addr.val = c.addr.val + sign (!k)
  near : ahead a c
  color : c.color = a.color
  ink : Thirteen.along a.kind → c.dominant = a.dominant
  arm : Thirteen.along a.kind → a.kind = .channel k

/-- With the fixed part, the link is a statement on the two ages: the inner cell is level or one age ahead. -/
theorem Bond.tieC (b : Bond c a k) (l : layer a c) : siblings c a (!k) := by
  have ng {m : Kind} (n : m ≠ .channel k) (e : c.kind = m) : False := n (e.symm.trans b.kind)
  refine ⟨by rw [b.kind]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩,b.live,
    .inl ⟨.inr ⟨b.near,l⟩,b.addr,⟨fun e => (ng (fun h => Kind.noConfusion h) e).elim,fun e => absurd e b.body⟩,
      ⟨fun m => (ng (fun h => Kind.noConfusion h) m).elim,fun _ al => ⟨b.kind.trans (b.arm al).symm,b.ink al⟩⟩,?_⟩,b.color,
      fun e => (ng (fun h => Kind.noConfusion h) e).elim⟩
  rw [Bool.not_not]
  exact ⟨fun _ e => (ng (fun h => Kind.noConfusion h) e).elim,fun al _ => ⟨(b.arm al).trans b.kind.symm,(b.ink al).symm⟩⟩

/-- A sibling which is nearer to the centre and not at age zero is level or one age ahead. -/
theorem layer_of (near : ahead a c) (pos : 0 < a.age.val) (sib : siblings c a j) : layer a c := by
  rcases sib.2.2.1 with w|w
  · rcases w.1 with m|m
    · exact absurd m.1 (lt_asymm near)
    · exact m.2
  · rcases w.crossing with m|m
    · exact absurd m.1 (lt_asymm near)
    · exact absurd m.2.1 pos.ne'

/-- In the growth window no end permit applies and the next age exists. -/
theorem window (s : Level) [Wide s] {n : ℕ} (lo : 0 < n) (hi : n ≤ s.compute) : n+105 < s.U ∧ n < s.U-1 := by
  have q := (stages s).1
  have := compute_two s
  have := far_enough s
  omega

end cells

section time
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x u y : ℤ} {q t a b : Time} {k : Bool}

/-- The dwell which ends at b. -/
theorem before (r : rightConstant h) (f : finiteSwitches h) (y : ℤ) (pos : 0 < b) :
    ∃ w, w < b ∧ switch h y w ∧ (∀ τ, w ≤ τ → τ < b → h y τ = h y w) ∧ (∀ τ, τ < b → switch h y τ → τ ≤ w) ∧
      (switch h y b → Seven.nextSwitch h y w b) ∧ (¬switch h y b → h y b = h y w) := by
  have fin : {τ | τ < b ∧ switch h y τ}.Finite := (f y b).subset fun _ e => ⟨e.1.le,e.2⟩
  have ne : fin.toFinset.Nonempty := ⟨0,fin.mem_toFinset.mpr ⟨pos,Or.inl rfl⟩⟩
  have e : fin.toFinset.max' ne < b ∧ switch h y (fin.toFinset.max' ne) := fin.mem_toFinset.mp (Finset.max'_mem _ _)
  have m : ∀ τ, τ < b → switch h y τ → τ ≤ fin.toFinset.max' ne :=
    fun τ l d => Finset.le_max' _ _ (fin.mem_toFinset.mpr ⟨l,d⟩)
  generalize fin.toFinset.max' ne = w at e m
  have const : ∀ τ, w ≤ τ → τ < b → h y τ = h y w := by
    intro τ l g
    by_contra n
    obtain ⟨v,p,j,sv⟩ := change_between r l n
    exact p.not_ge (m v (j.trans_lt g) sv)
  refine ⟨w,e.1,e.2,const,m,fun sb => ⟨e.1,sb,fun τ i j => le_of_not_gt fun g => i.not_ge (m τ g j)⟩,fun nb => ?_⟩
  by_contra n
  obtain ⟨v,p,j,sv⟩ := change_between r e.1.le n
  rcases j.lt_or_eq with g|g
  · exact p.not_ge (m v g sv)
  · exact nb (g ▸ sv)

/-- Two starts of the same dwell show the same letter. -/
theorem same_dwell {w w' : Time} (wb : w < b) (wb' : w' < b) (c : ∀ τ, w ≤ τ → τ < b → h y τ = h y w)
    (c' : ∀ τ, w' ≤ τ → τ < b → h y τ = h y w') : h y w = h y w' :=
  (c _ (le_max_left _ _) (max_lt wb wb')).symm.trans (c' _ (le_max_right _ _) (max_lt wb wb'))

/-- The read behind a switch of a cell which was present since a. -/
theorem visit (pass : passed M h) (r : rightConstant h) (f : finiteSwitches h) (ab : a < b) (sb : switch h y b)
    (g : guard M h y b true) (on : ∀ τ, a ≤ τ → τ < b → M.L.present (h y τ)) :
    ∃ w e, w < e ∧ e < b ∧ b < e+M.P.upper ∧ (∀ τ, w ≤ τ → τ < b → h y τ = h y w) ∧ (∀ τ, τ < b → switch h y τ → τ ≤ w) ∧
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h e) y) (h y b) := by
  obtain ⟨w,wb,sw,const,mx,nx,_⟩ := before r f y (zero_le.trans_lt ab)
  have onw : M.L.present (h y w) := by
    have p := on (max a w) (le_max_left _ _) (max_lt ab wb)
    rwa [const _ (le_max_right _ _) (max_lt ab wb)] at p
  obtain ⟨e,we,eb,up,_,made⟩ := observation pass r f sw (nx sb) onw g
  have pl : 0 < M.P.lower/4 := by have := M.P.pos; positivity
  exact ⟨w,e,we,(lt_add_of_pos_right _ pl).trans_le eb,up,const,mx,made⟩

/-- A number which no switch lowers does not go down. -/
theorem climbs (r : rightConstant h) (f : finiteSwitches h) {F : S → ℕ} {τ₁ τ₂ : Time} (l : τ₁ ≤ τ₂)
    (step : ∀ b, τ₁ < b → b ≤ τ₂ → switch h y b →
      ∃ w, w < b ∧ (∀ τ, w ≤ τ → τ < b → h y τ = h y w) ∧ F (h y w) ≤ F (h y b)) :
    F (h y τ₁) ≤ F (h y τ₂) := by
  by_contra n
  obtain ⟨b,l1,l2,sb,nb,bef⟩ := firstExit r f (x := y) (P := fun v => F (h y τ₁) ≤ F v) l le_rfl n
  obtain ⟨w,wb,const,le⟩ := step b l1 l2 sb
  have m := max_lt l1 wb
  have p := bef (max τ₁ w) (le_max_left _ _) m
  rw [const _ (le_max_right _ _) m] at p
  exact nb (p.trans le)

/-- The first time at which a statement on two sites fails. -/
theorem pair_exit (r : rightConstant h) (f : finiteSwitches h) {P : S → S → Prop} (l : q ≤ t) (i : P (h x q) (h u q))
    (n : ¬P (h x t) (h u t)) : ∃ b, q < b ∧ b ≤ t ∧ ¬P (h x b) (h u b) ∧ ∀ τ, q ≤ τ → τ < b → P (h x τ) (h u τ) := by
  let h' : History ℤ (S × S) := fun _ τ => (h x τ,h u τ)
  have sw : ∀ (y : ℤ) b, switch h' y b → switch h x b ∨ switch h u b := by
    rintro y b (e|⟨⟨s₁,s₂⟩,⟨w,wb,lv⟩,ne⟩)
    · exact .inl (.inl e)
    · by_cases e : h x b = s₁
      · right
        exact .inr ⟨s₂,⟨w,wb,fun τ a c => (Prod.ext_iff.mp (lv τ a c)).2⟩,fun e' => ne (Prod.ext e e')⟩
      · left
        exact .inr ⟨s₁,⟨w,wb,fun τ a c => (Prod.ext_iff.mp (lv τ a c)).1⟩,e⟩
  have r' : rightConstant h' := by
    intro y τ
    obtain ⟨a,la,ca⟩ := r x τ
    obtain ⟨b,lb,cb⟩ := r u τ
    exact ⟨min a b,lt_min la lb,fun v l g =>
      Prod.ext (ca v l (g.trans_le (min_le_left _ _))) (cb v l (g.trans_le (min_le_right _ _)))⟩
  have f' : finiteSwitches h' := fun y τ =>
    ((f x τ).union (f u τ)).subset fun b e => (sw y b e.2).imp (fun c => ⟨e.1,c⟩) (fun c => ⟨e.1,c⟩)
  obtain ⟨b,l1,l2,_,nb,bef⟩ := firstExit r' f' (x := 0) (P := fun v => P v.1 v.2) l i n
  exact ⟨b,l1,l2,nb,bef⟩

/-- **A member sender** is not under a freeze mark. -/
def mellow (z : Law s M) (h : History ℤ S) (u : ℤ) (q t : Time) : Prop :=
  ∀ τ, q ≤ τ → τ ≤ t → (z.at' h u τ).kind = .member → (z.at' h u τ).core.val.frozen.val = 0

theorem mellow.part {q' t' : Time} (m : mellow z h u q t) (l : q ≤ q') (g : t' ≤ t) : mellow z h u q' t' :=
  fun τ a c => m τ (l.trans a) (c.trans g)

/-- **The sender's own surroundings** at u. -/
structure Post (z : Law s M) (h : History ℤ S) (u : ℤ) (k : Bool) (q t : Time) : Prop where
  pass : passed M h
  right : rightConstant h
  finite : finiteSwitches h
  gu : ∀ τ, q ≤ τ → τ ≤ t → guard M h u τ true
  sender : ∀ τ, q ≤ τ → τ ≤ t → Ready (z.cell (h u τ)) k
  -- a member sender is not under a freeze mark: a frozen member changes its age without the march test
  still : mellow z h u q t

/-- **The surroundings of the pair**: the child at x, its sender at u on side !k. Every line is a statement on the states of
cells or on what a port shows. -/
structure Tie (z : Law s M) (h : History ℤ S) (x u : ℤ) (k : Bool) (q t : Time) : Prop extends Post z h u k q t where
  gx : ∀ τ, q ≤ τ → τ ≤ t → guard M h x τ true
  inner : ∀ τ, q ≤ τ → τ ≤ t → M.L.present (h x τ) →
    (z.look h x τ).side (!k) = z.cell (h u τ) ∧
      ((z.at' h x τ).core.val.color = (z.at' h u τ).core.val.color → (z.look h x τ).adjacent (!k) = true)
  outer : ∀ τ, q ≤ τ → τ ≤ t → (z.at' h x τ).kind.live →
    (z.look h u τ).side k = z.cell (h x τ) ∧
      ((z.at' h x τ).core.val.color = (z.at' h u τ).core.val.color → (z.look h u τ).adjacent k = true)
  calm : ∀ τ, q ≤ τ → τ ≤ t → (z.at' h x τ).kind = .channel k → (z.at' h x τ).core.val.age.val ≤ s.compute →
    ∀ j, ¬Seventeen.offer (read (z.look h x τ)) j
  far : ∀ τ, q ≤ τ → τ ≤ t → (z.at' h x τ).kind = .channel k → (z.at' h x τ).core.val.age.val ≤ s.compute → fair (z.look h x τ) k

/-- **One switch of the sender.** Kind, address and colour stay; the age stays, or it rises by one after a passed march
test on the read, with the march counter at one before and loaded after. -/
theorem Post.sender_visit (T : Post z h u k q t) (qb : q < b) (bt : b ≤ t) (sb : switch h u b) :
    ∃ w e, w < e ∧ e < b ∧ b < e+M.P.upper ∧ (∀ τ, w ≤ τ → τ < b → h u τ = h u w) ∧ (∀ τ, τ < b → switch h u τ → τ ≤ w) ∧
      (z.at' h u b).kind = (z.at' h u w).kind ∧ (z.at' h u b).core.val.addr = (z.at' h u w).core.val.addr ∧
      ((z.at' h u b).core.val.color = (z.at' h u w).core.val.color ∧
        (Thirteen.along (z.at' h u w).kind → (z.at' h u b).core.val.dominant = (z.at' h u w).core.val.dominant)) ∧
      lull (z.at' h u w) ≤ lull (z.at' h u b)+1 ∧
      ((z.at' h u b).core.val.age.val = (z.at' h u w).core.val.age.val ∨
        ((z.at' h u w).marchWait.val = 1 ∧ mayMarch (cells (z.look h u e)) ∧
          (z.at' h u b).core.val.age.val = (z.at' h u w).core.val.age.val+1 ∧ (z.at' h u b).marchWait = loaded p₁)) := by
  have on : ∀ τ, q ≤ τ → τ < b → M.L.present (h u τ) :=
    fun τ l g => (z.present _).mpr (T.sender τ l (g.le.trans bt)).live.1
  obtain ⟨w,e,we,eb,up,const,mx,made⟩ := visit T.pass T.right T.finite qb sb (T.gu b qb.le bt) on
  have m := max_lt qb (we.trans eb)
  have ew : h u (max q w) = h u w := const _ (le_max_right _ _) m
  have ee : h u e = h u w := const e we.le eb
  have re : Ready (z.cell (h u e)) k := by
    rw [ee,←ew]; exact T.sender _ (le_max_left _ _) (m.le.trans bt)
  have cool := T.still
  have st' : (z.cell (h u e)).2.kind = .member → (z.cell (h u e)).2.core.val.frozen.val = 0 := by
    rw [ee,←ew]; exact cool _ (le_max_left _ _) (m.le.trans bt)
  have st := st'
  have o := z.writes (h := h) (x := u) (b := e) ((z.present _).mpr re.live.1) made
  have rb := T.sender b qb.le bt
  obtain ⟨a1,a2,a3,a4,a5,_⟩ := o.live_stepC re.live rb.live ((Nat.zero_le _).trans_lt rb.low)
  have win := window s re.low re.high
  have A : (z.cell (h u b)).2.kind = (z.cell (h u e)).2.kind ∧
      (z.cell (h u b)).2.core.val.addr = (z.cell (h u e)).2.core.val.addr ∧
      ((z.cell (h u b)).2.core.val.color = (z.cell (h u e)).2.core.val.color ∧
        (Thirteen.along (z.cell (h u e)).2.kind → (z.cell (h u b)).2.core.val.dominant = (z.cell (h u e)).2.core.val.dominant)) ∧
      lull (z.cell (h u e)).2 ≤ lull (z.cell (h u b)).2+1 ∧
      ((z.cell (h u b)).2.core.val.age.val = (z.cell (h u e)).2.core.val.age.val ∨
        ((z.cell (h u e)).2.marchWait.val = 1 ∧ mayMarch (cells (z.look h u e)) ∧
          (z.cell (h u b)).2.core.val.age.val = (z.cell (h u e)).2.core.val.age.val+1 ∧
          (z.cell (h u b)).2.marchWait = loaded p₁)) := by
    refine ⟨a1,a2,⟨a3,fun al => ?_⟩,?_,?_⟩
    · refine o.ink_stepC re.live rb.live ?_
      rw [show (z.cell (h u b)).2.kind = (z.cell (h u e)).2.kind from a1]
      exact al
    · unfold lull
      rw [a5]
      exact lull_step (march_spent (z.look h u e))
    · rcases age_cases (i := z.look h u e) st with c|⟨one,may,c⟩
      · exact .inl (by rw [a4,c]; rfl)
      · refine .inr ⟨one,may,?_,a5.trans (march_fires _ one may)⟩
        rw [a4,c]
        exact (plus_age win.2).1
  rw [ee] at A
  exact ⟨w,e,we,eb,up,const,mx,A⟩

/-- Kind, address and colour of the sender do not change. -/
theorem Post.fixed (T : Post z h u k q t) {τ : Time} (l : q ≤ τ) (g : τ ≤ t) :
    (z.at' h u τ).kind = (z.at' h u q).kind ∧ (z.at' h u τ).core.val.addr = (z.at' h u q).core.val.addr ∧
      ((z.at' h u τ).core.val.color = (z.at' h u q).core.val.color ∧
        (Thirteen.along (z.at' h u q).kind → (z.at' h u τ).core.val.dominant = (z.at' h u q).core.val.dominant)) := by
  by_contra n
  obtain ⟨b,l1,l2,sb,nb,bef⟩ := firstExit T.right T.finite (x := u) (P := fun v => (z.cell v).2.kind = (z.at' h u q).kind ∧
    (z.cell v).2.core.val.addr = (z.at' h u q).core.val.addr ∧ ((z.cell v).2.core.val.color = (z.at' h u q).core.val.color ∧
      (Thirteen.along (z.at' h u q).kind → (z.cell v).2.core.val.dominant = (z.at' h u q).core.val.dominant)))
    l ⟨rfl,rfl,rfl,fun _ => rfl⟩ n
  obtain ⟨w,e,we,eb,_,const,_,a1,a2,a3,_⟩ := T.sender_visit l1 (l2.trans g) sb
  have m := max_lt l1 (we.trans eb)
  have p := bef (max q w) (le_max_left _ _) m
  rw [const _ (le_max_right _ _) m] at p
  exact nb ⟨a1.trans p.1,a2.trans p.2.1,a3.1.trans p.2.2.1,fun al => (a3.2 (p.1 ▸ al)).trans (p.2.2.2 al)⟩

/-- The age of the sender does not go back. -/
theorem Post.rises (T : Post z h u k q t) {τ₁ τ₂ : Time} (l : q ≤ τ₁) (m : τ₁ ≤ τ₂) (g : τ₂ ≤ t) :
    (z.at' h u τ₁).core.val.age.val ≤ (z.at' h u τ₂).core.val.age.val := by
  refine climbs T.right T.finite (y := u) (F := fun v => (z.cell v).2.core.val.age.val) m fun b l1 l2 sb => ?_
  obtain ⟨w,e,we,eb,_,const,_,_,_,_,_,ag⟩ := T.sender_visit (l.trans_lt l1) (l2.trans g) sb
  refine ⟨w,we.trans eb,const,?_⟩
  change (z.at' h u w).core.val.age.val ≤ (z.at' h u b).core.val.age.val
  rcases ag with c|⟨_,_,c,_⟩ <;> omega

/-- **Within one upper period the sender marches at most once**, and after a march its next call is not a march: the march
counter was loaded with 132 calls and less than two lower dwells have passed. -/
theorem Post.slow (T : Post z h u k q t) (ratio : 2*M.P.upper ≤ 3*M.P.lower) (short : t < q+M.P.upper) (l : q ≤ t) :
    (z.at' h u t).core.val.age.val = (z.at' h u q).core.val.age.val ∨
      ((z.at' h u t).core.val.age.val = (z.at' h u q).core.val.age.val+1 ∧ (z.at' h u t).marchWait.val ≠ 1) := by
  by_cases same : (z.at' h u t).core.val.age.val = (z.at' h u q).core.val.age.val
  · exact .inl same
  right
  obtain ⟨b,qb,bt,sb,nb,bef⟩ := firstExit T.right T.finite (x := u)
    (P := fun v => (z.cell v).2.core.val.age.val = (z.at' h u q).core.val.age.val) l rfl same
  obtain ⟨w,e,we,eb,_,const,_,_,_,_,_,ag⟩ := T.sender_visit qb bt sb
  have m := max_lt qb (we.trans eb)
  have p := bef (max q w) (le_max_left _ _) m
  rw [const _ (le_max_right _ _) m] at p
  have p' : (z.at' h u w).core.val.age.val = (z.at' h u q).core.val.age.val := p
  rcases ag with c|⟨_,_,c,ld⟩
  · exact (nb (c.trans p')).elim
  have two : lull (z.at' h u b) = 2 := by unfold lull; rw [ld]; rfl
  have rest : ∀ τ, b ≤ τ → τ ≤ t → 2 ≤ (z.at' h u τ).marchWait.val := by
    intro τ l1 l2
    have db : b+((lull (z.at' h u b):ℕ):Time)*M.P.lower ≤ τ+((lull (z.at' h u τ):ℕ):Time)*M.P.lower :=
      debt_bound T.pass T.right T.finite (fun b' a c => T.gu b' (qb.le.trans a.le) (c.trans l2)) l1 sb
        (fun b' a c => (z.present _).mpr (T.sender b' (qb.le.trans a) (c.trans l2)).live.1)
        (fun v => lull (z.cell v).2) (by
          intro b' a c _ u' a' c' made
          have ru := T.sender u' (qb.le.trans a'.le) (c'.le.trans (c.trans l2))
          have rb := T.sender b' (qb.le.trans a.le) (c.trans l2)
          exact (z.writes (h := h) (x := u) (b := u') ((z.present _).mpr ru.live.1) made).restsC ru.live rb.live
            ((Nat.zero_le _).trans_lt rb.low))
    by_contra lt
    have zero : lull (z.at' h u τ) = 0 := by unfold lull; split_ifs <;> omega
    rw [two,zero] at db
    have db2 : b+2*M.P.lower ≤ τ := by simpa using db
    have h1 : b+2*M.P.lower < b+M.P.upper := db2.trans_lt ((l2.trans_lt short).trans (add_lt_add_left qb _))
    have h2 : 2*M.P.lower < M.P.upper := lt_of_add_lt_add_left h1
    have h3 : 2*(2*M.P.lower) < 2*M.P.upper := mul_lt_mul_of_pos_left h2 (by norm_num)
    have h5 : 3*M.P.lower ≤ 2*(2*M.P.lower) := by
      rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    exact h5.not_gt (h3.trans_le ratio)
  have nt : (z.at' h u t).marchWait.val ≠ 1 := by have := rest t bt le_rfl; omega
  refine ⟨?_,nt⟩
  by_contra ne
  have cb : (z.at' h u b).core.val.age.val = (z.at' h u q).core.val.age.val+1 := by rw [c,p']
  obtain ⟨b2,l1,l2,sb2,nb2,bef2⟩ := firstExit T.right T.finite (x := u)
    (P := fun v => (z.cell v).2.core.val.age.val = (z.at' h u q).core.val.age.val+1) bt cb ne
  obtain ⟨w2,e2,we2,eb2,_,const2,_,_,_,_,_,ag2⟩ := T.sender_visit (qb.trans l1) l2 sb2
  have m2 := max_lt l1 (we2.trans eb2)
  have p2 := bef2 (max b w2) (le_max_left _ _) m2
  have r2 := rest (max b w2) (le_max_left _ _) (m2.le.trans l2)
  have s2 : z.at' h u (max b w2) = z.at' h u w2 := congrArg (fun v => (z.cell v).2) (const2 _ (le_max_right _ _) m2)
  rw [s2] at r2
  rw [const2 _ (le_max_right _ _) m2] at p2
  have p2' : (z.at' h u w2).core.val.age.val = (z.at' h u q).core.val.age.val+1 := p2
  rcases ag2 with c2|⟨one,_⟩
  · exact nb2 (c2.trans p2')
  · omega

/-- What holds of the two cells at each time: the child `c` against its state `c₀` at the start, and the ages. -/
structure Held (k : Bool) (c₀ c a : Cell s) : Prop where
  kind : c.kind = .channel k
  addr : c.addr = c₀.addr
  color : c.color = c₀.color
  tone : c.dominant = c₀.dominant
  low : 0 < c.age.val
  lay : layer a c

theorem Bond.move {c₀ a₀ c a : Cell s} (b : Bond c₀ a₀ k) (kc : c.kind = .channel k) (ac : c.addr = c₀.addr)
    (cc : c.color = c₀.color) (dc : c.dominant = c₀.dominant) (ka : a.kind = a₀.kind) (aa : a.addr = a₀.addr)
    (ca : a.color = a₀.color ∧ (Thirteen.along a₀.kind → a.dominant = a₀.dominant)) : Bond c a k := by
  refine ⟨kc,by rw [ka]; exact b.live,by rw [ka]; exact b.body,by rw [aa,ac]; exact b.addr,?_,by rw [cc,ca.1]; exact b.color,
    by rw [ka]; exact fun al => dc.trans ((b.ink al).trans (ca.2 al).symm),by rw [ka]; exact b.arm⟩
  have n := b.near
  unfold ahead centerDist at n ⊢
  rw [aa,ac]
  exact n

/-- **The start of the link**: at a switch of x the two cells are linked. Nothing on where x stands in the arm. -/
structure Knot (z : Law s M) (h : History ℤ S) (x u : ℤ) (k : Bool) (q : Time) : Prop where
  sw : switch h x q
  bond : Bond (z.at' h x q).core.val (z.at' h u q).core.val k
  lay : layer (z.at' h u q).core.val (z.at' h x q).core.val
  low : 0 < (z.at' h x q).core.val.age.val
  -- the timer of the child was not touched yet
  full : (z.at' h x q).death = fresh p₁
  -- the sender is level with the child, or its next call is not a march
  fresh : (z.at' h u q).core.val.age.val = (z.at' h x q).core.val.age.val ∨ (z.at' h u q).marchWait.val ≠ 1

/-- **The start**: the link, and x is an arm cell which is not the last one. -/
structure Seed (z : Law s M) (h : History ℤ S) (x u : ℤ) (k : Bool) (q : Time) : Prop extends Knot z h x u k q where
  tip : ¬endCell k (z.at' h x q).core.val.toHead
  room : ¬channelLimit (z.at' h x q).repair.toActor k
  base : ¬endCell (!k) (z.at' h x q).core.val.toHead ∨ (z.at' h x q).core.val.addr.val = endAddr s k + sign k

/-- **One switch of the child** while the link held up to it. Its read is after the start. The child stays a growth cell
with its address, colour and permissions; its age stays, or rises by one to at most the age of the sender as read; and it
is a sender if its new age is in the window. -/
theorem Tie.link_visit₀ (T : Tie z h x u k q t) (sd : Knot z h x u k q) (qb : q < b) (bt : b ≤ t) (sb : switch h x b)
    (inv : ∀ τ, q ≤ τ → τ < b → Held k (z.at' h x q).core.val (z.at' h x τ).core.val (z.at' h u τ).core.val)
    (tm : ∀ τ, q ≤ τ → τ < b → (z.at' h x τ).death = fresh p₁) :
    (z.at' h x b).death = fresh p₁ ∧
    ∃ w e, q ≤ w ∧ w < e ∧ e < b ∧ (∀ τ, w ≤ τ → τ < b → h x τ = h x w) ∧
      (z.at' h x b).kind = .channel k ∧ (z.at' h x b).core.val.addr = (z.at' h x w).core.val.addr ∧
      ((z.at' h x b).core.val.color = (z.at' h x w).core.val.color ∧ (z.at' h x b).core.val.dominant = (z.at' h x w).core.val.dominant) ∧
      (z.at' h x b).core.val.growing = (z.at' h x w).core.val.growing ∧
      ((z.at' h x b).core.val.age.val = (z.at' h x w).core.val.age.val ∨
        ((z.at' h x b).core.val.age.val = (z.at' h x w).core.val.age.val+1 ∧
          (z.at' h x w).core.val.age.val+1 ≤ (z.at' h u e).core.val.age.val)) ∧
      (¬endCell k (z.at' h x q).core.val.toHead → ¬channelLimit (z.at' h x q).repair.toActor k →
        (¬endCell (!k) (z.at' h x q).core.val.toHead ∨ (z.at' h x q).core.val.addr.val = endAddr s k + sign k) →
        (z.at' h x b).core.val.age.val ≤ s.compute → Ready (z.cell (h x b)) k) := by
  have live : ∀ τ, q ≤ τ → τ < b → (z.at' h x τ).kind.live := fun τ l g => by
    have e : (z.at' h x τ).kind = .channel k := (inv τ l g).kind
    rw [e]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have on : ∀ τ, q ≤ τ → τ < b → M.L.present (h x τ) := fun τ l g => (z.present _).mpr (live τ l g).1
  obtain ⟨w,e,we,eb,_,const,mx,made⟩ := visit T.pass T.right T.finite qb sb (T.gx b qb.le bt) on
  have qw : q ≤ w := mx q qb sd.sw
  have qe : q ≤ e := qw.trans we.le
  have et : e ≤ t := eb.le.trans bt
  have H := inv e qe eb
  have F := T.toPost.fixed qe et
  have rS := T.sender e qe et
  obtain ⟨sd1,ad⟩ := T.inner e qe et (on e qe eb)
  have bd : Bond (z.at' h x e).core.val (z.at' h u e).core.val k := sd.bond.move H.kind H.addr H.color H.tone F.1 F.2.1 F.2.2
  have sib : siblings (z.at' h x e).core.val (z.at' h u e).core.val (!k) := bd.tieC H.lay
  have e1 : ((z.look h x e).side (!k)).2.core.val = (z.at' h u e).core.val :=
    congrArg (fun v : Control.S s => v.2.core.val) sd1
  have sib' : siblings (cells (z.look h x e)).center ((cells (z.look h x e)).side (!k)) (!k) := by
    change siblings (z.at' h x e).core.val ((z.look h x e).side (!k)).2.core.val (!k)
    rw [e1]; exact sib
  have pair : paired (cells (z.look h x e)) (!k) := ⟨ad bd.color,sib'⟩
  have tip : ¬endCell k (z.at' h x q).core.val.toHead → ¬endCell k (z.at' h x e).core.val.toHead := by
    intro n
    unfold endCell index at n ⊢
    rw [H.addr]; exact n
  have lim : ¬channelLimit (z.at' h x q).repair.toActor k → ¬channelLimit (front (z.look h x e)).center k := by
    intro n m
    refine n ?_
    unfold channelLimit at m ⊢
    have a : (z.at' h x e).core.val.addr.val = (z.at' h x q).core.val.addr.val := by rw [H.addr]
    exact a.symm.trans m
  have sup : (¬endCell (!k) (z.at' h x q).core.val.toHead ∨ (z.at' h x q).core.val.addr.val = endAddr s k + sign k) →
      armSupport (front (z.look h x e)) k := by
    intro base
    rcases base with n|n
    · refine .inl ⟨pair,?_⟩
      change ¬endCell (!k) (z.at' h x e).core.val.toHead
      unfold endCell index at n ⊢
      rw [H.addr]; exact n
    · refine .inr ⟨⟨.inl H.kind,?_⟩,pair⟩
      change (z.at' h x e).core.val.addr.val = _
      rw [H.addr]; exact n
  have hi : (z.at' h x e).core.val.age.val ≤ s.compute := H.lay.1.trans rS.high
  have dy : ((z.look h x e).side (!k)).2.death.dying = false := by rw [sd1]; exact rS.fit
  have o := z.writes (h := h) (x := x) (b := e) (on e qe eb) made
  obtain ⟨c0,c1,c2,c3,c4,c5,c6⟩ := o.link_stepC (z.cell (h x b)).1 H.kind H.low hi pair (T.calm e qe et H.kind hi)
    (T.far e qe et H.kind hi) (tm e qe eb) dy
  have A : (z.cell (h x b)).2.kind = .channel k ∧ (z.cell (h x b)).2.core.val.addr = (z.cell (h x e)).2.core.val.addr ∧
      ((z.cell (h x b)).2.core.val.color = (z.cell (h x e)).2.core.val.color ∧
        (z.cell (h x b)).2.core.val.dominant = (z.cell (h x e)).2.core.val.dominant) ∧
      (z.cell (h x b)).2.core.val.growing = (z.cell (h x e)).2.core.val.growing ∧
      ((z.cell (h x b)).2.core.val.age.val = (z.cell (h x e)).2.core.val.age.val ∨
        ((z.cell (h x b)).2.core.val.age.val = (z.cell (h x e)).2.core.val.age.val+1 ∧
          (z.cell (h x e)).2.core.val.age.val+1 ≤ (z.at' h u e).core.val.age.val)) := by
    have lx : (z.cell (h x e)).2.kind.live := live e qe eb
    refine ⟨c1,c2,⟨c3,o.ink_stepC lx (by rw [c1]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩)
      (by rw [c1]; cases k <;> simp [Thirteen.along])⟩,c4,?_⟩
    rcases c5 with c|⟨may,c⟩
    · exact .inl (congrArg (fun a : Age s => a.val) c)
    · right
      have pa : (plus (z.at' h x e).core.val).age.val = (z.at' h x e).core.val.age.val+1 :=
        (plus_age (window s H.low hi).2).1
      rcases may.2.2 (!k) (ad bd.color) sib' with n|n
      · have n' : siblings (plus (z.at' h x e).core.val) (z.at' h u e).core.val (!k) := by
          rw [←e1]; exact n
        have ly := layer_of (c := plus (z.at' h x e).core.val) bd.near ((Nat.zero_le _).trans_lt rS.low) n'
        exact ⟨(congrArg (fun a : Age s => a.val) c).trans pa,le_of_eq_of_le pa.symm ly.1⟩
      · have km : (z.at' h x e).core.val.kind = .member := n.1
        exact Kind.noConfusion (H.kind.symm.trans km)
  rw [const e we.le eb] at A
  exact ⟨c0,w,e,qw,we,eb,const,A.1,A.2.1,A.2.2.1,A.2.2.2.1,A.2.2.2.2,fun n nl b' => c6 (sup b') (tip n) (lim nl)⟩

/-- **While the link holds the timer of the child stays full.** -/
theorem Tie.full (T : Tie z h x u k q t) (sd : Knot z h x u k q) (bt : b ≤ t)
    (inv : ∀ τ, q ≤ τ → τ < b → Held k (z.at' h x q).core.val (z.at' h x τ).core.val (z.at' h u τ).core.val)
    {τ : Time} (l : q ≤ τ) (g : τ < b) : (z.at' h x τ).death = fresh p₁ := by
  by_contra n
  obtain ⟨c,qc,cτ,sc,nc,bef⟩ := firstExit T.right T.finite (x := x) (P := fun v => (z.cell v).2.death = fresh p₁) l sd.full n
  exact nc (T.link_visit₀ sd qc ((cτ.trans g.le).trans bt) sc (fun σ a e => inv σ a (e.trans (cτ.trans_lt g)))
    (fun σ a e => bef σ a e)).1

/-- **One switch of the child** while the link held up to it. Its read is after the start. The child stays a growth cell
with its address, colour and permissions; its age stays, or rises by one to at most the age of the sender as read; and it
is a sender if its new age is in the window. -/
theorem Tie.link_visit (T : Tie z h x u k q t) (sd : Knot z h x u k q) (qb : q < b) (bt : b ≤ t) (sb : switch h x b)
    (inv : ∀ τ, q ≤ τ → τ < b → Held k (z.at' h x q).core.val (z.at' h x τ).core.val (z.at' h u τ).core.val) :
    ∃ w e, q ≤ w ∧ w < e ∧ e < b ∧ (∀ τ, w ≤ τ → τ < b → h x τ = h x w) ∧
      (z.at' h x b).kind = .channel k ∧ (z.at' h x b).core.val.addr = (z.at' h x w).core.val.addr ∧
      ((z.at' h x b).core.val.color = (z.at' h x w).core.val.color ∧ (z.at' h x b).core.val.dominant = (z.at' h x w).core.val.dominant) ∧
      (z.at' h x b).core.val.growing = (z.at' h x w).core.val.growing ∧
      ((z.at' h x b).core.val.age.val = (z.at' h x w).core.val.age.val ∨
        ((z.at' h x b).core.val.age.val = (z.at' h x w).core.val.age.val+1 ∧
          (z.at' h x w).core.val.age.val+1 ≤ (z.at' h u e).core.val.age.val)) ∧
      (¬endCell k (z.at' h x q).core.val.toHead → ¬channelLimit (z.at' h x q).repair.toActor k →
        (¬endCell (!k) (z.at' h x q).core.val.toHead ∨ (z.at' h x q).core.val.addr.val = endAddr s k + sign k) →
        (z.at' h x b).core.val.age.val ≤ s.compute → Ready (z.cell (h x b)) k) :=
  (T.link_visit₀ sd qb bt sb inv fun _ l g => T.full sd bt inv l g).2

/-- **One switch of the child** which is not the last arm cell: moreover it is a sender if its new age is in the window. -/
theorem Tie.child_visit (T : Tie z h x u k q t) (sd : Seed z h x u k q) (qb : q < b) (bt : b ≤ t) (sb : switch h x b)
    (inv : ∀ τ, q ≤ τ → τ < b → Held k (z.at' h x q).core.val (z.at' h x τ).core.val (z.at' h u τ).core.val) :
    ∃ w e, q ≤ w ∧ w < e ∧ e < b ∧ (∀ τ, w ≤ τ → τ < b → h x τ = h x w) ∧
      (z.at' h x b).kind = .channel k ∧ (z.at' h x b).core.val.addr = (z.at' h x w).core.val.addr ∧
      ((z.at' h x b).core.val.color = (z.at' h x w).core.val.color ∧ (z.at' h x b).core.val.dominant = (z.at' h x w).core.val.dominant) ∧
      (z.at' h x b).core.val.growing = (z.at' h x w).core.val.growing ∧
      ((z.at' h x b).core.val.age.val = (z.at' h x w).core.val.age.val ∨
        ((z.at' h x b).core.val.age.val = (z.at' h x w).core.val.age.val+1 ∧
          (z.at' h x w).core.val.age.val+1 ≤ (z.at' h u e).core.val.age.val)) ∧
      ((z.at' h x b).core.val.age.val ≤ s.compute → Ready (z.cell (h x b)) k) := by
  obtain ⟨w,e,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := T.link_visit sd.toKnot qb bt sb inv
  exact ⟨w,e,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10 sd.tip sd.room sd.base⟩

/-- **The link lasts**, wherever the child stands in the arm. -/
theorem Tie.bound (T : Tie z h x u k q t) (sd : Knot z h x u k q) {τ : Time} (l : q ≤ τ) (g : τ ≤ t) :
    Held k (z.at' h x q).core.val (z.at' h x τ).core.val (z.at' h u τ).core.val := by
  by_contra n
  obtain ⟨b,qb,bτ,nb,inv⟩ := pair_exit T.right T.finite
    (P := fun v w => Held k (z.at' h x q).core.val (z.cell v).2.core.val (z.cell w).2.core.val) l
    ⟨sd.bond.kind,rfl,rfl,rfl,sd.low,sd.lay⟩ n
  have bt := bτ.trans g
  have inv' : ∀ τ, q ≤ τ → τ < b → Held k (z.at' h x q).core.val (z.at' h x τ).core.val (z.at' h u τ).core.val := inv
  obtain ⟨wx,wxb,_,cx,mx,_,sx⟩ := before T.right T.finite x (zero_le.trans_lt qb)
  obtain ⟨wu,wub,swu,cu,_,_,su⟩ := before T.right T.finite u (zero_le.trans_lt qb)
  have qwx : q ≤ wx := mx q qb sd.sw
  -- the child's age does not go back before b
  have cmono : ∀ τ₁ τ₂, q ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ < b →
      (z.at' h x τ₁).core.val.age.val ≤ (z.at' h x τ₂).core.val.age.val := by
    intro τ₁ τ₂ l1 l2 l3
    refine climbs T.right T.finite (y := x) (F := fun v => (z.cell v).2.core.val.age.val) l2 fun b' m1 m2 sb' => ?_
    have b'b := m2.trans_lt l3
    obtain ⟨w,e,_,we,eb,const,_,_,_,_,ag,_⟩ := T.link_visit sd (l1.trans_lt m1) (b'b.le.trans bt) sb'
      (fun τ a c => inv' τ a (c.trans b'b))
    refine ⟨w,we.trans eb,const,?_⟩
    change (z.at' h x w).core.val.age.val ≤ (z.at' h x b').core.val.age.val
    rcases ag with c|⟨c,_⟩ <;> omega
  -- a time at which both show what they show just before b
  have θb := max_lt wxb wub
  have θq : q ≤ max wx wu := qwx.trans (le_max_left _ _)
  have ex : z.at' h x (max wx wu) = z.at' h x wx := congrArg (fun v => (z.cell v).2) (cx _ (le_max_left _ _) θb)
  have eu : z.at' h u (max wx wu) = z.at' h u wu := congrArg (fun v => (z.cell v).2) (cu _ (le_max_right _ _) θb)
  have Hw := inv' _ θq θb
  rw [ex,eu] at Hw
  have xconst : ∀ e, wx ≤ e → e < b → (z.at' h x e).core.val.age.val = (z.at' h x wx).core.val.age.val := fun e l1 l2 => by
    rw [show z.at' h x e = z.at' h x wx from congrArg (fun v => (z.cell v).2) (cx e l1 l2)]
  have uconst : ∀ e, wu ≤ e → e < b → (z.at' h u e).core.val.age.val = (z.at' h u wu).core.val.age.val := fun e l1 l2 => by
    rw [show z.at' h u e = z.at' h u wu from congrArg (fun v => (z.cell v).2) (cu e l1 l2)]
  have xle : ∀ e, q ≤ e → e < b → (z.at' h x e).core.val.age.val ≤ (z.at' h x wx).core.val.age.val := fun e l1 l2 => by
    rcases le_total wx e with c|c
    · exact (xconst e c l2).le
    · exact cmono e wx l1 c wxb
  have ule : ∀ e, q ≤ e → e < b → (z.at' h u e).core.val.age.val ≤ (z.at' h u wu).core.val.age.val := fun e l1 l2 => by
    rcases le_total wu e with c|c
    · exact (uconst e c l2).le
    · exact T.toPost.rises l1 c (wub.le.trans bt)
  -- the child at b
  have CB : (z.at' h x b).kind = .channel k ∧ (z.at' h x b).core.val.addr = (z.at' h x wx).core.val.addr ∧
      ((z.at' h x b).core.val.color = (z.at' h x wx).core.val.color ∧ (z.at' h x b).core.val.dominant = (z.at' h x wx).core.val.dominant) ∧
      (z.at' h x b).core.val.growing = (z.at' h x wx).core.val.growing ∧
      ((z.at' h x b).core.val.age.val = (z.at' h x wx).core.val.age.val ∨
        ∃ e, q ≤ e ∧ e < b ∧ (z.at' h x b).core.val.age.val = (z.at' h x wx).core.val.age.val+1 ∧
          (z.at' h x wx).core.val.age.val+1 ≤ (z.at' h u e).core.val.age.val) := by
    by_cases sb : switch h x b
    · obtain ⟨w,e,qw,we,eb,const,a1,a2,a3,a4,a5,_⟩ := T.link_visit sd qb bt sb inv'
      have same : z.at' h x w = z.at' h x wx := congrArg (fun v => (z.cell v).2) (same_dwell (we.trans eb) wxb const cx)
      rw [same] at a2 a3 a4 a5
      exact ⟨a1,a2,a3,a4,a5.imp id fun c => ⟨e,qw.trans we.le,eb,c⟩⟩
    · have same : z.at' h x b = z.at' h x wx := congrArg (fun v => (z.cell v).2) (sx sb)
      rw [same]
      exact ⟨Hw.kind,rfl,⟨rfl,rfl⟩,rfl,.inl rfl⟩
  -- the sender at b
  have SB : (z.at' h u b).core.val.age.val = (z.at' h u wu).core.val.age.val ∨
      ∃ e, wu < e ∧ e < b ∧ (z.at' h u wu).marchWait.val = 1 ∧ mayMarch (cells (z.look h u e)) ∧
        (z.at' h u b).core.val.age.val = (z.at' h u wu).core.val.age.val+1 := by
    by_cases sb : switch h u b
    · obtain ⟨w,e,we,eb,_,const,mxu,_,_,_,_,ag⟩ := T.toPost.sender_visit qb bt sb
      have same : z.at' h u w = z.at' h u wu := congrArg (fun v => (z.cell v).2) (same_dwell (we.trans eb) wub const cu)
      rw [same] at ag
      exact ag.imp id fun c => ⟨e,(mxu wu wub swu).trans_lt we,eb,c.1,c.2.1,c.2.2.1⟩
    · exact .inl (by rw [show z.at' h u b = z.at' h u wu from congrArg (fun v => (z.cell v).2) (su sb)])
  have lay : layer (z.at' h u b).core.val (z.at' h x b).core.val := by
    have L := Hw.lay
    unfold layer at L ⊢
    rcases CB.2.2.2.2 with c|⟨e,qe,eb,c,le⟩
    · rcases SB with a|⟨e,we,eb,one,may,a⟩
      · omega
      · have key : (z.at' h u wu).core.val.age.val ≤ (z.at' h x wx).core.val.age.val := by
          rcases le_or_gt q e with qe|eq
          · -- the sender read the child after the start: its march test saw the link
            have et := eb.le.trans bt
            have H1 := inv' e qe eb
            have F1 := T.toPost.fixed qe et
            have rS := T.sender e qe et
            have kx : (z.at' h x e).kind = .channel k := H1.kind
            obtain ⟨sd1,ad⟩ := T.outer e qe et (by rw [kx]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩)
            have bd := sd.bond.move H1.kind H1.addr H1.color H1.tone F1.1 F1.2.1 F1.2.2
            have sib := bd.tieC H1.lay
            have sk : siblings (z.at' h u e).core.val (z.at' h x e).core.val k := by
              have w := Thirteen.swap _ _ _ sib
              rwa [Bool.not_not] at w
            have e1 : ((z.look h u e).side k).2.core.val = (z.at' h x e).core.val :=
              congrArg (fun v : Control.S s => v.2.core.val) sd1
            have sk' : siblings (cells (z.look h u e)).center ((cells (z.look h u e)).side k) k := by
              change siblings (z.at' h u e).core.val ((z.look h u e).side k).2.core.val k
              rw [e1]; exact sk
            have win := window s rS.low rS.high
            rcases may.2.2 k (ad bd.color) sk' with n|n
            · have n' : siblings (plus (z.at' h u e).core.val) (z.at' h x e).core.val k := by
                rw [←e1]; exact n
              have n'' := Thirteen.swap _ _ _ n'
              have pa : (plus (z.at' h u e).core.val).age.val = (z.at' h u e).core.val.age.val+1 := (plus_age win.2).1
              have ly := layer_of (a := plus (z.at' h u e).core.val) bd.near (by rw [pa]; exact Nat.succ_pos _) n''
              have l2 := ly.2
              have := uconst e we.le eb
              have := xle e qe eb
              omega
            · have w1 : (cells (z.look h u e)).center.age.val+105 < s.U := win.1
              have n4 := n.2.2.2.1
              omega
          · -- the read is older than the child: the sender's call is the first after the start
            have sq : z.at' h u q = z.at' h u wu := congrArg (fun v => (z.cell v).2) (cu q (we.le.trans eq.le) qb)
            have f := sd.fresh
            rw [sq] at f
            have := cmono q wx le_rfl qwx wxb
            rcases f with f|f
            · omega
            · exact (f one).elim
        omega
    · have := ule e qe eb
      rcases SB with a|⟨_,_,_,_,_,a⟩ <;> omega
  refine nb ⟨CB.1,CB.2.1.trans Hw.addr,CB.2.2.1.1.trans Hw.color,CB.2.2.1.2.trans Hw.tone,?_,lay⟩
  have := Hw.low
  change 0 < (z.at' h x b).core.val.age.val
  rcases CB.2.2.2.2 with c|⟨_,_,_,c,_⟩ <;> omega

/-- **The link lasts.** -/
theorem Tie.held (T : Tie z h x u k q t) (sd : Seed z h x u k q) {τ : Time} (l : q ≤ τ) (g : τ ≤ t) :
    Held k (z.at' h x q).core.val (z.at' h x τ).core.val (z.at' h u τ).core.val := T.bound sd.toKnot l g

/-- **The link part of lineage**, for any arm cell, the last one too: present, a growth cell and a sibling of its sender. -/
theorem Tie.link (T : Tie z h x u k q t) (sd : Knot z h x u k q) {τ : Time} (l : q ≤ τ) (g : τ ≤ t) :
    M.L.present (h x τ) ∧ (z.at' h x τ).kind = .channel k ∧
      siblings (z.at' h x τ).core.val (z.at' h u τ).core.val (!k) := by
  have H := T.bound sd l g
  have F := T.toPost.fixed l g
  exact ⟨(z.present _).mpr fun e => Kind.noConfusion (H.kind.symm.trans e),H.kind,
    (sd.bond.move H.kind H.addr H.color H.tone F.1 F.2.1 F.2.2).tieC H.lay⟩

/-- What the child reads on its inner side while the link holds: its sender as a sibling. -/
theorem Tie.pair (T : Tie z h x u k q t) (sd : Knot z h x u k q) {τ : Time} (l : q ≤ τ) (g : τ ≤ t) :
    paired (cells (z.look h x τ)) (!k) := by
  obtain ⟨on,_,sib⟩ := T.link sd l g
  obtain ⟨sd1,ad⟩ := T.inner τ l g on
  have e1 : ((z.look h x τ).side (!k)).2.core.val = (z.at' h u τ).core.val :=
    congrArg (fun v : Control.S s => v.2.core.val) sd1
  refine ⟨ad sib.2.2.2.1,?_⟩
  change siblings (z.at' h x τ).core.val ((z.look h x τ).side (!k)).2.core.val (!k)
  rw [e1]; exact sib

/-- **The sender part of lineage**: a cell which is not the last of the arm is a sender from its first own switch after the
start on. -/
theorem Tie.readyC (T : Tie z h x u k q t) (sd : Seed z h x u k q) {v τ : Time} (qv : q < v) (sv : switch h x v) (vτ : v ≤ τ)
    (g : τ ≤ t) : Ready (z.cell (h x τ)) k := by
  obtain ⟨v',v'τ,sv',eq,mxv⟩ := latest T.right T.finite x τ
  have qv' : q < v' := qv.trans_le (mxv v vτ sv)
  have vt := v'τ.trans g
  obtain ⟨w,e,_,_,_,_,_,_,_,_,_,rd⟩ := T.child_visit sd qv' vt sv' (fun σ a c => T.held sd a (c.le.trans vt))
  rw [eq]
  exact rd ((T.held sd qv'.le vt).lay.1.trans (T.sender v' qv'.le vt).high)

/-- **The start at an installation.** The call which installs the child read its sender at r and switched at q. Whatever the
sender did in between, the two are linked at q, and the sender's next call cannot break the link. -/
theorem Post.knot {r : Time} (T : Post z h u k r q) (ratio : 2*M.P.upper ≤ 3*M.P.lower) (rq : r ≤ q)
    (short : q < r+M.P.upper) (sw : switch h x q) (on : M.L.present (h x r))
    (made : Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h r) x) (h x q))
    (lat : (z.at' h x r).kind = .latent) (seat : Seated (z.look h x r) (!k)) (due : dueExt (z.look h x r) (!k) false)
    (sees : (z.look h x r).side (!k) = z.cell (h u r))
    (body : (z.at' h u r).kind ≠ .germ)
    (out : if k then center s ≤ (z.at' h u r).core.val.addr.val else (z.at' h u r).core.val.addr.val ≤ center s) :
    Knot z h x u k q := by
  have o := z.writes (h := h) (x := x) (b := r) on made
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := child_fields seat due lat
  rw [Bool.not_not] at f1 f4
  have nv : (z.cell (h x q)).2.kind ≠ .vac := by
    rw [o.editC,←update_kind,f1]; exact fun h => Kind.noConfusion h
  obtain ⟨c,kd,td,_⟩ := o.as_updateC nv
  have ec : (z.at' h x q).core.val = (update' (z.look h x r)).core.val := congrArg Subtype.val c
  have es : ((z.look h x r).side (!k)).2.core.val = (z.at' h u r).core.val :=
    congrArg (fun v : Control.S s => v.2.core.val) sees
  rw [es] at f2 f3 f4 f5
  rw [←ec] at f2 f3 f4 f5
  have F := T.fixed rq le_rfl
  have sl := T.slow ratio short rq
  have rr := T.sender r le_rfl rq
  have rq' := T.sender q rq le_rfl
  have ag := congrArg (fun a : Age s => a.val) f2
  have ag' : (z.at' h x q).core.val.age.val = (z.at' h u r).core.val.age.val := ag
  have ka : Thirteen.along (z.at' h x q).core.val.kind := by
    rw [show (z.at' h x q).core.val.kind = .channel k from kd.trans f1]; cases k <;> simp [Thirteen.along]
  have link : (Thirteen.along (z.at' h u r).kind → (z.at' h x q).core.val.dominant = (z.at' h u r).core.val.dominant) ∧
      (Thirteen.along (z.at' h u r).kind → (z.at' h u r).kind = .channel k) := by
    rcases f5.2.2.1 with w|w
    · have w1 := w.2.2.2.1.2 ka
      exact ⟨fun al => (w1 al).2,fun al => (w1 al).1.symm.trans (kd.trans f1)⟩
    · have U3 : 1 < s.U := by have := window s rr.low rr.high; omega
      rcases w.crossing with ⟨_,c⟩|⟨_,c⟩ <;> unfold cutPair at c <;> omega
  refine ⟨sw,⟨kd.trans f1,rq'.live,fun e => body (F.1.symm.trans e),?_,?_,(show _ = _ from f5.2.2.2.1).trans F.2.2.1.symm,
      by rw [show (z.at' h u q).core.val.kind = (z.at' h u r).kind from F.1]; exact fun al => (link.1 al).trans (F.2.2.2 al).symm,by rw [show (z.at' h u q).core.val.kind = (z.at' h u r).kind from F.1]; exact link.2⟩,
    ?_,lt_of_lt_of_eq rr.low ag'.symm,td.trans f6,?_⟩
  · rw [F.2.1,f4,Thirteen.reverse_sign]; ring
  · unfold ahead centerDist
    rw [F.2.1,f4]
    exact step_out k _ _ out
  · unfold layer
    rcases sl with e|⟨e,_⟩ <;> omega
  · rcases sl with e|⟨e,n⟩
    · exact .inl (e.trans ag'.symm)
    · exact .inr n

/-- The surroundings with the sender at the pitch behind x: the ports of the two cells show each other. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.tieC (z : Law s M) (pass : passed M h) (legal : Regular M.L.vacancy M.B h)
    (gx : ∀ τ, q ≤ τ → τ ≤ t → guard M h x τ true) (gu : ∀ τ, q ≤ τ → τ ≤ t → guard M h (giver M x k) τ true)
    (sender : ∀ τ, q ≤ τ → τ ≤ t → Ready (z.cell (h (giver M x k) τ)) k)
    (still : mellow z h (giver M x k) q t)
    (calm : ∀ τ, q ≤ τ → τ ≤ t → (z.at' h x τ).kind = .channel k → (z.at' h x τ).core.val.age.val ≤ s.compute →
      ∀ j, ¬Seventeen.offer (read (z.look h x τ)) j)
    (far : ∀ τ, q ≤ τ → τ ≤ t → (z.at' h x τ).kind = .channel k → (z.at' h x τ).core.val.age.val ≤ s.compute →
      fair (z.look h x τ) k) :
    Tie z h x (giver M x k) k q t where
  pass := pass
  right := legal.right
  finite := legal.finite
  gu := gu
  sender := sender
  still := still
  gx := gx
  calm := calm
  far := far
  inner := fun τ l g on => by
    have see := (z.live_iff _).mp (sender τ l g).live
    have e := z.sender_at legal (.inl rfl) (gx τ l g) on see
    exact ⟨e.1,fun hue => e.2.mpr ⟨rfl,z.fits_hue on see.1 hue⟩⟩
  outer := fun τ l g lv => by
    have back : giver M (giver M x k) (!k) = x := by cases k <;> simp [giver,Ten.shift]
    have onu := (z.present _).mpr (sender τ l g).live.1
    have see : seenLetter M.L (h (giver M (giver M x k) (!k)) τ) := by rw [back]; exact (z.live_iff _).mp lv
    have e := z.sender_at (x := giver M x k) (k := !k) legal (.inl rfl) (gu τ l g) onu see
    rw [back,Bool.not_not] at e
    exact ⟨e.1,fun hue => e.2.mpr ⟨rfl,z.fits_hue onu (((z.present _).mpr lv.1)) hue.symm⟩⟩

end time

end
end Gacs.Paper.SteadyBirth.Chan
