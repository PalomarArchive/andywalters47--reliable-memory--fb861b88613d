module

public import Wait.Fresh

/-! CLAUDE_1, 22 December 2026. §17.5. Clock readings are carried across a strike.
Of two far apart sites the strike misses one. That member lives on with a slow clock, and
in the swept strip after the strike every site between has the phase of its neighbours.
So thirty billion dwells after the strike each member has nearly the phase of the old row. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Phase.Flank (P)
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t v u w r p q z d s c E T o' : Time}
    {i k n m l : ℕ} {dir : Bool}

theorem long_cone (s : Level) : 30000000000*s.high ≤ (↑(200000000000:ℕ):Time)*(s.low/4) := by
  have ratio : 2*s.high ≤ 3*s.low := (limits s).2.2.2.2
  simp only [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat,
    NNReal.coe_natCast] at ratio ⊢
  norm_num
  linarith only [ratio,NNReal.coe_nonneg s.low]

/-- Every age stays this far from the cut on the last row before the strike. -/
def Clear (j : MachineStage g) (o : ℤ) (a b : Time) : Prop :=
  ∀ w ∈ Set.Icc a b, members j.r j.h o w ∧
    ∀ k < j.s.Q, (stateRow j.r j.h o w k).age.val+200000000001 < j.s.U

/-- An unguarded test leaves a strike close by. Any place, any dates. -/
theorem cone_hit_at {o edge t : Time} {k : ℕ} (on : k < j.s.Q) (early : o+j.s.high ≤ t) (late : t ≤ edge)
    (bad : ¬guard j.M j.h (Nineteen.place j.s oY k) t true) :
    ∃ z w, j.strike oY o edge z w ∧ |z-Nineteen.place j.s oY k| ≤ 5*(j.s.B:ℤ) := by
  by_contra! none
  apply bad
  apply Fourteen.cover
  rintro w low high ⟨z,side,hit⟩
  change t < w+4*j.s.high at low
  change w ≤ t+3*j.s.high at high
  have close : |z-Nineteen.place j.s oY k| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true,show j.M.B=j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  apply (none z w _).not_ge close
  have where' := test_band (s:=j.s) (x:=oY) on (y:=Nineteen.place j.s oY k) (by simp) close
  have inside := Ten.in_I.mp where'
  simp only [Bool.false_eq_true,ite_false] at inside
  refine ⟨?_,?_,high.trans (add_le_add_left late _),hit⟩
  · unfold Stage.reach
    omega
  rw [show w+4*j.s.high = w+3*j.s.high+j.s.high by ring] at low
  exact lt_of_add_lt_add_right (early.trans_lt low)

/-- At most one of two separated tests can fail. -/
theorem two_tests_at {o a b : Time} {k : ℕ} (band : j.protectedBand oY oA o oV)
    {l : ℕ} (left : k < j.s.Q) (right : l < j.s.Q)
    (apart : k+30 ≤ l) (start : o+j.s.high ≤ a) (stop : a ≤ oV)
    (start' : o+j.s.high ≤ b) (stop' : b ≤ oV)
    (bad : ¬guard j.M j.h (Nineteen.place j.s oY k) a true) :
    guard j.M j.h (Nineteen.place j.s oY l) b true := by
  by_contra fail
  obtain ⟨y,u,first,within⟩ := cone_hit_at (o:=o) left start stop bad
  obtain ⟨z,v,other,near⟩ := cone_hit_at (o:=o) right start' stop' fail
  have close := (j.near_hit band first other).1
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have h : (k:ℤ)+30 ≤ l := by exact_mod_cast apart
  have w := mul_le_mul_of_nonneg_right h pos.le
  rw [add_mul] at w
  unfold Nineteen.place at near within
  rw [abs_le] at near within
  unfold Restore.near at close
  omega

/-- One of two far apart members lives through the strike. -/
theorem survive (band : j.protectedBand oY oA o' oV)
    (oa : o'+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b) (rows : Clear j oY a b)
    (bt : b ≤ T) (cost : T ≤ b+30000000000*j.s.high) (tv : T ≤ oV)
    (hk : Stage.inside j.s k 200000000000) (hl : Stage.inside j.s l 200000000000)
    (gap : k+400000000030 ≤ l) :
    ∃ x, (x = k ∨ x = l) ∧ ∀ t ∈ Set.Icc b T, belonging j.A oY (pitch j oY x) t ∧
      MemberRun j.A (pitch j oY x) b t := by
  have at' : a ≤ T := (le_self_add.trans warm).trans bt
  have base : a ≤ b := le_self_add.trans warm
  have use (i : ℕ) (room : Stage.inside j.s i 200000000000)
      (clean : j.cleanStrip oY i 200000000000 a T) :
      ∀ t ∈ Set.Icc b T, belonging j.A oY (pitch j oY i) t ∧
        MemberRun j.A (pitch j oY i) b t := by
    have cone := j.reserve_cone (o:=oY) (m:=0) (n:=200000000000) (Sprout.funds j)
      (by rwa [Nat.zero_add]) warm
      (fun w h => ⟨(rows w h).1,fun k near => by
        have on := Nat.lt_of_succ_lt (Stage.around.inner
          (by rwa [Nat.zero_add] : Stage.inside j.s i (0+200000000000)) near).2
        have := (rows w h).2 k on
        omega⟩) (by rwa [Nat.zero_add]) bt (cost.trans (add_le_add_right (long_cone j.s) _))
    have self : Stage.around i 0 i := ⟨le_rfl,le_rfl⟩
    have on : i < j.s.Q := by unfold Stage.inside at room; omega
    intro t date
    have run : MemberRun j.A (pitch j oY i) b t :=
      ⟨j.ground,date.1,fun w g => (cone _ ⟨base.trans g.1,g.2.trans date.2⟩).1.life i self,
        fun w g => clean i (self.weaken (Nat.zero_le _)) w ⟨base.trans g.1,g.2.trans date.2⟩⟩
    refine ⟨?_,run⟩
    have eq := run.fixed (j.table (Sprout.funds j))
    have mem : (atCell j.A ⟨pitch j oY i,t⟩).kind = .member := run.live t ⟨date.1,le_rfl⟩
    refine ⟨((Twelve.placed _ _ (j.data (pitch j oY i) t).core.property).1 mem).symm.trans ?_,mem⟩
    have res : index (atCell j.A ⟨pitch j oY i,b⟩).toHead = (i:ℤ) :=
      (rows b ⟨base,le_rfl⟩).1.1.2 i on
    have now : index (atCell j.A ⟨pitch j oY i,t⟩).toHead = (i:ℤ) := eq.trans res
    change pitch j oY i-index (atCell j.A ⟨pitch j oY i,t⟩).toHead*j.s.B = oY
    rw [now]
    unfold Cradle.Splice.pitch Nineteen.place
    ring
  by_cases good : j.cleanStrip oY k 200000000000 a T
  · exact ⟨k,.inl rfl,use k hk good⟩
  refine ⟨l,.inr rfl,use l hl ?_⟩
  unfold cleanStrip at good
  push Not at good
  obtain ⟨p,hp,r,hr,bad⟩ := good
  intro q hq s hs
  have pon := Nat.lt_of_succ_lt (Stage.around.inner hk hp).2
  have qon := Nat.lt_of_succ_lt (Stage.around.inner hl hq).2
  exact two_tests_at band pon qon (by unfold Stage.around at hp hq; omega)
    (oa.trans hr.1) (hr.2.trans tv) (oa.trans hs.1) (hs.2.trans tv) bad

theorem Strip.flank (f : Strip j o d w E) (lo : 1000 ≤ m) (hi : m+1000 ≤ j.s.Q/2) (dir : Bool) :
    Phase.Flank.Strip j o dir m w E :=
  ⟨lo,hi,Span.floor f.warm,(Damage.checked_from f.dry).later f.warm,f.spent,f.row⟩

/-- Phases differ little between any two sites of one half, at nearby dates. -/
theorem Strip.wander (f : Strip j o d w E) (start : w ≤ c)
    (span : v = c+11000000000*j.s.high) (stop : v ≤ E) (dir : Bool) (n : ℕ) :
    ∀ {m k : ℕ} {s z : Time}, 1000 ≤ m → m+1000 ≤ j.s.Q/2 → 1000 ≤ k → k+1000 ≤ j.s.Q/2 →
    m ≤ k+n → k ≤ m+n → c+6600000000*j.s.high ≤ s → s ≤ v → c+6600000000*j.s.high ≤ z → z ≤ v →
    belonging j.A o (P j o dir m) s → belonging j.A o (P j o dir k) z →
    Phase.phase j (P j o dir m) s ≤ Phase.phase j (P j o dir k) z+(n+1)*270000000000000 := by
  induction n with
  | zero =>
    intro m k s z lo hi _ _ mk km a1 a2 b1 b2 here there
    obtain rfl : m = k := by omega
    have one := Phase.Flank.adjacent (f.flank lo hi dir) (k:=m) (m:=0) (n:=0)
      (by unfold Stage.around; omega) start span stop (by decide) (by decide)
      a1 a2 b1 b2 here there
    simp only [Nat.add_zero] at one
    omega
  | succ n ih =>
    intro m k s z lo hi lo' hi' mk km a1 a2 b1 b2 here there
    have pos := Damage.positive j.s
    have middle (x : ℕ) (l : 1000 ≤ x) (r : x+1000 ≤ j.s.Q/2) :
        ∃ p, c+6600000000*j.s.high ≤ p ∧ p ≤ v ∧ belonging j.A o (P j o dir x) p := by
      have mid : c+6600000000*j.s.high ≤ v := by
        rw [span]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
      obtain ⟨p,_,first,last,mem⟩ := Phase.Flank.later (f.flank l r dir) (k:=x)
        (by unfold Stage.around; omega) (v:=c+6600000000*j.s.high) (start.trans le_self_add)
        (mid.trans stop)
      refine ⟨p,first,last.trans ?_,mem⟩
      rw [span]
      rify at pos ⊢
      linarith only [pos]
    rcases lt_trichotomy m k with lt|eq|gt
    · obtain ⟨p,p1,p2,mem⟩ := middle (m+1) (by omega) (by omega)
      have one := Phase.Flank.adjacent (f.flank lo hi dir) (k:=m) (m:=0) (n:=1)
        (by unfold Stage.around; omega) start span stop (by decide) le_rfl a1 a2 p1 p2 here mem
      have two := ih (m:=m+1) (k:=k) (by omega) (by omega) lo' hi' (by omega) (by omega)
        p1 p2 b1 b2 mem there
      simp only [Nat.add_zero] at one
      omega
    · subst eq
      exact (ih lo hi lo' hi' (Nat.le_add_right _ _) (Nat.le_add_right _ _) a1 a2 b1 b2
        here there).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
    obtain ⟨x,rfl⟩ : ∃ x, m = x+1 := ⟨m-1,by omega⟩
    obtain ⟨p,p1,p2,mem⟩ := middle x (by omega) (by omega)
    have one := Phase.Flank.adjacent (f.flank (m:=x) (by omega) (by omega) dir) (k:=x) (m:=1) (n:=0)
      (by unfold Stage.around; omega) start span stop le_rfl (by decide) a1 a2 p1 p2 here mem
    have two := ih (m:=x) (k:=k) (by omega) (by omega) lo' hi' (by omega) (by omega)
      p1 p2 b1 b2 mem there
    simp only [Nat.add_zero] at one
    omega

theorem long_run (run : ∀ t ∈ Set.Icc b T, MemberRun j.A (pitch j o i) b t)
    (bt : b ≤ T) (cost : T ≤ b+30000000000*j.s.high) :
    Phase.phase j (pitch j o i) T ≤ Phase.phase j (pitch j o i) b+60000000006 ∧
      Phase.phase j (pitch j o i) b ≤ Phase.phase j (pitch j o i) T+60000000006 := by
  have pos := Damage.positive j.s
  have step (c t : Time) (bc : b ≤ c) (ct : c ≤ t) (tT : t ≤ T) (short : t ≤ c+10000000000*j.s.high) :
      Phase.phase j (pitch j o i) t ≤ Phase.phase j (pitch j o i) c+20000000002 ∧
        Phase.phase j (pitch j o i) c ≤ Phase.phase j (pitch j o i) t+20000000002 := by
    have r := run t ⟨bc.trans ct,tT⟩
    have r' : MemberRun j.A (pitch j o i) c t := ⟨r.ground,ct,
      fun a h => r.live a ⟨bc.trans h.1,h.2⟩,fun a h => r.tests a ⟨bc.trans h.1,h.2⟩⟩
    exact ⟨Phase.piece r' short,Phase.priorPiece r' short⟩
  let x := min (b+10000000000*j.s.high) T
  let y := min (x+10000000000*j.s.high) T
  have bx : b ≤ x := le_min le_self_add bt
  have xT : x ≤ T := min_le_right _ _
  have xy : x ≤ y := le_min le_self_add xT
  have yT : y ≤ T := min_le_right _ _
  have last : T ≤ y+10000000000*j.s.high := by
    rcases le_total T (x+10000000000*j.s.high) with h|h
    · rw [show y = T from min_eq_right h]; exact le_self_add
    rcases le_total T (b+10000000000*j.s.high) with k|k
    · rw [show x = T from min_eq_right k] at h
      have eq : T ≤ x := (min_eq_right k).ge
      exact (eq.trans xy).trans le_self_add
    rw [show y = x+10000000000*j.s.high from min_eq_left h,
      show x = b+10000000000*j.s.high from min_eq_left k]
    rify at cost ⊢
    linarith only [cost]
  have one := step b x le_rfl bx xT (min_le_left _ _)
  have two := step x y bx xy yT (min_le_left _ _)
  have three := step y T (bx.trans xy) yT le_rfl last
  omega

theorem phase_near (row : members j.r j.h o b) (hi : i < j.s.Q) (hk : k < j.s.Q)
    (left : i ≤ k+n) (right : k ≤ i+n) :
    Phase.phase j (pitch j o k) b ≤ Phase.phase j (pitch j o i) b+n := by
  have one := pitch_distance (n:=n) row.2.1 hi _ hk left right
  have two := pitch_distance (n:=n) row.2.1 hk _ hi right left
  change min (stateRow j.r j.h o b k).age.val (j.s.U-(stateRow j.r j.h o b k).age.val) ≤
    min (stateRow j.r j.h o b i).age.val (j.s.U-(stateRow j.r j.h o b i).age.val)+n
  omega

/-- The phase of each inner member soon after the strike is that of the old row. -/
theorem carry (f : Strip j oY d w E) (band : j.protectedBand oY oA o' oV)
    (oa : o'+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b) (rows : Clear j oY a b)
    (bw : b ≤ w) (start : w ≤ c) (span : T = c+11000000000*j.s.high)
    (cost : T ≤ b+30000000000*j.s.high) (stop : T ≤ E) (tv : T ≤ oV)
    (inside : Dusk.Bulk j.s i) (first : c+6600000000*j.s.high ≤ s) (last : s ≤ T)
    (here : belonging j.A oY (pitch j oY i) s) :
    Phase.phase j (pitch j oY i) s ≤ Phase.phase j (pitch j oY i) b+300000000000000000000000000 ∧
    Phase.phase j (pitch j oY i) b ≤ Phase.phase j (pitch j oY i) s+300000000000000000000000000 := by
  have wide := Debit.broadWidth j
  have bc : b ≤ c := bw.trans start
  have cT : c+6600000000*j.s.high ≤ T := first.trans last
  have bT : b ≤ T := bc.trans (le_self_add.trans cT)
  obtain ⟨m,lo,hi,dir,rfl⟩ := (bulk inside).position
  have row := (rows b ⟨le_self_add.trans warm,le_rfl⟩).1
  have finish (x : ℕ) (xl : 1000 ≤ x) (xr : x+1000 ≤ j.s.Q/2) (near : x ≤ m+1000000000000)
      (near' : m ≤ x+1000000000000)
      (live : ∀ t ∈ Set.Icc b T, belonging j.A oY (P j oY dir x) t ∧
        MemberRun j.A (P j oY dir x) b t) :
      Phase.phase j (P j oY dir m) s ≤ Phase.phase j (P j oY dir m) b+300000000000000000000000000 ∧
      Phase.phase j (P j oY dir m) b ≤ Phase.phase j (P j oY dir m) s+300000000000000000000000000 := by
    have drift : Phase.phase j (P j oY dir x) T ≤ Phase.phase j (P j oY dir x) b+60000000006 ∧
        Phase.phase j (P j oY dir x) b ≤ Phase.phase j (P j oY dir x) T+60000000006 :=
      long_run (o:=oY) (i:=Spine.edge j.s dir x) (fun t h => (live t h).2) bT cost
    have mem := (live T ⟨bT,le_rfl⟩).1
    have out := f.wander start span stop dir 1000000000000 lo hi xl xr near' near
      first last cT le_rfl here mem
    have back := f.wander start span stop dir 1000000000000 xl xr lo hi near near'
      cT le_rfl first last mem here
    have sm : Spine.edge j.s dir m < j.s.Q := by cases dir <;> simp [Spine.edge] <;> omega
    have sx : Spine.edge j.s dir x < j.s.Q := by cases dir <;> simp [Spine.edge] <;> omega
    have g1 : Spine.edge j.s dir m ≤ Spine.edge j.s dir x+1000000000000 := by
      cases dir <;> simp [Spine.edge] <;> omega
    have g2 : Spine.edge j.s dir x ≤ Spine.edge j.s dir m+1000000000000 := by
      cases dir <;> simp [Spine.edge] <;> omega
    have r1 := phase_near row sm sx g1 g2
    have r2 := phase_near row sx sm g2 g1
    change Phase.phase j (P j oY dir x) b ≤ Phase.phase j (P j oY dir m) b+_ at r1
    change Phase.phase j (P j oY dir m) b ≤ Phase.phase j (P j oY dir x) b+_ at r2
    omega
  have choose (x y : ℕ) (xl : 300000000000 ≤ x) (xy : x+400000000030 ≤ y)
      (yr : y+300000000000 ≤ j.s.Q/2) :
      ∃ z, (z = x ∨ z = y) ∧ ∀ t ∈ Set.Icc b T, belonging j.A oY (P j oY dir z) t ∧
        MemberRun j.A (P j oY dir z) b t := by
    cases dir
    · obtain ⟨z,pick,live⟩ := survive (k:=j.s.Q-1-y) (l:=j.s.Q-1-x) band oa warm rows bT cost tv
        (by unfold Stage.inside; omega) (by unfold Stage.inside; omega) (by omega)
      rcases pick with rfl|rfl
      · exact ⟨y,.inr rfl,by exact live⟩
      · exact ⟨x,.inl rfl,by exact live⟩
    · obtain ⟨z,pick,live⟩ := survive (k:=x) (l:=y) band oa warm rows bT cost tv
        (by unfold Stage.inside; omega) (by unfold Stage.inside; omega) xy
      exact ⟨z,pick,by exact live⟩
  by_cases left : m+2000000000000 ≤ j.s.Q/2
  · obtain ⟨z,pick,live⟩ := choose (m+300000000000) (m+900000000000) (by omega) (by omega) (by omega)
    exact finish z (by omega) (by omega) (by omega) (by omega) live
  obtain ⟨z,pick,live⟩ := choose (m-900000000000) (m-300000000000) (by omega) (by omega) (by omega)
  exact finish z (by omega) (by omega) (by omega) (by omega) live

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.carry
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.wander
