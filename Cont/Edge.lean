module

public import Cont.Armready

/-! **The outside of a row while it converts.** No pin crosses an end, since the partner of an end member is an arm cell, and arm
cells hold no pin. A member beyond an end which offers membership would hold a claim of an overlapping base. For a row which was
filled from the left no order to extend beats the arm or a member. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- An arm cell which is written over another word holds no pin. -/
theorem wing_blank (f : Follows i d) (lv : d.kind.live) (nm : d.kind ≠ .member) (ng : d.kind ≠ .germ) :
    d.repair.frozen.val = 0 := by
  by_cases l : i.center.2.kind.live
  · refine blank_call f l (fun m => ?_) lv
    exact nm ((arm_motion f l lv nm).2.1.symm.trans m)
  have cases3 : i.center.2.kind = .vac ∨ i.center.2.kind = .latent := by
    cases h : i.center.2.kind <;> simp_all [Kind.live]
  rcases cases3 with v|la
  · exfalso
    have k := f.kind
    have e : change i = birthEdit i := by unfold change; exact ite_eq_left v
    rw [e] at k
    unfold birthEdit at k
    split_ifs at k
    · have : d.kind = .latent := k
      simp [this,Kind.live] at lv
    · have : d.kind = .vac := k
      simp [this,Kind.live] at lv
  · obtain ⟨b,c,k,rule,_,read,pos,ok,eq⟩ := f.nongerm la lv ng
    have zz : d.kind = c := congrArg (fun y : Cell s => y.kind) eq
    subst c
    have e : d.repair.frozen = if armSeed d.kind then ⟨0,by decide⟩ else _ := congrArg (fun v : Cell s => v.frozen) eq
    rw [e,ite_eq_left]
    cases h : d.kind <;> simp_all [Kind.live,armSeed]

end call

variable {p : Design} {d : ℝ} {j : Stage p d} {x z : ℤ} {a N n k : ℕ} {D dir : Bool}

/-- **An arm cell holds no pin**, from date 2 H of a strip on. -/
theorem Site.no_pin (S : Site j x a N) (late : 2*highN j.s ≤ n) (nN : n ≤ N) (on : arm j x (date a n))
    (ng : (j.data x (date a n)).kind ≠ .germ) : (j.data x (date a n)).repair.frozen.val = 0 := by
  have step : ∀ i, i+1 ≤ N → j.A.h x (date a (i+1)) ≠ j.A.h x (date a i) → arm j x (date a (i+1)) →
      (j.data x (date a (i+1))).kind ≠ .germ → (j.data x (date a (i+1))).repair.frozen.val = 0 := by
    intro i iN ch o g
    obtain ⟨u,r,_⟩ := S.follows iN ch o.1
    exact wing_blank (j.physical (atTime j.A.h u) x _ r.called) o.1 o.2 g
  by_cases all : ∀ i, n-2*highN j.s ≤ i → i ≤ n → aliveAt j x (date a i)
  · have run := S.runs nN all
    have lives : ∀ t, date a (n-2*highN j.s) ≤ t → t ≤ date a n → aliveAt j x t := fun t l h => by
      obtain ⟨i,q,e,_,s⟩ := grid_of (j := j) l h
      have e' : j.data x t = j.data x (date a i) := congrArg (fun z => (j.cell z).2) (s x)
      unfold aliveAt
      rw [e']
      exact all i q e
    let work (z : j.L.S) : ℕ := if (j.cell z).2.kind.live ∧ (j.cell z).2.kind ≠ .member ∧ (j.cell z).2.kind ≠ .germ ∧
      (j.cell z).2.repair.frozen.val ≠ 0 then 1 else 0
    have done : work (j.h x (date a n)) = 0 := by
      refine Fourteen.ready run (work := work) (N := 1) (fun z => by simp only [work]; split <;> omega) ?_ ?_
      · intro t z l r action
        have f : Follows (j.readControl x t) (j.cell z).2 := j.physical _ _ _ action
        left
        simp only [work]
        exact ite_eq_right fun ⟨lv,nm,ng,no⟩ => no (wing_blank f lv nm ng)
      · change date a (n-2*highN j.s)+tau 1 ((highN j.s:ℕ):Time) ≤ date a n
        unfold tau date
        exact_mod_cast (by omega : a+(n-2*highN j.s)+(1+1)*highN j.s ≤ a+n)
    by_contra no
    have one : work (j.h x (date a n)) = 1 := ite_eq_left ⟨on.1,on.2,ng,no⟩
    omega
  · push Not at all
    obtain ⟨q,_,qn,off⟩ := all
    have main : ∀ i, q ≤ i → i ≤ N → arm j x (date a i) → (j.data x (date a i)).kind ≠ .germ →
        (j.data x (date a i)).repair.frozen.val = 0 := by
      intro i qi
      induction i, qi using Nat.le_induction with
      | base => intro _ o _; exact (off o.1).elim
      | succ i qi ih =>
        intro iN o g
        by_cases st : j.A.h x (date a (i+1)) = j.A.h x (date a i)
        · have e : j.data x (date a (i+1)) = j.data x (date a i) := congrArg (fun z => (j.cell z).2) st
          have o' : arm j x (date a i) := by unfold arm at o ⊢; rw [← st]; exact o
          rw [e] at g ⊢
          exact ih (by omega) o' g
        · exact step i iN st o g
    exact main n qn nN on ng

/-- A side which is not vacant shows a cell less than two widths away. -/
theorem side_seen {u : Time} (nv : ((j.readControl x u).side dir).2.kind ≠ .vac) :
    ∃ y, Ten.nearSide j.s.B x dir y ∧ ((j.readControl x u).side dir).2 = j.data y u := by
  let r := Ten.neighborhood j.A.M.L j.A.M.B (atTime j.A.h u) x
  have e0 : ((j.readControl x u).side dir).2 = (j.cell ((ports j.A.M.L r).side dir)).2 := rfl
  have off : ¬j.A.M.L.present j.A.M.L.vacancy.vac := fun h => h j.A.M.L.vacancy.empty
  have bl : ∀ v, ¬j.A.M.L.present v → (j.cell v).2.kind = .vac := fun v h => by
    by_contra q
    exact h ((p.present j.n v).mpr q)
  rw [e0] at nv ⊢
  have seen : seenLetter j.A.M.L (r.side dir) := by
    by_contra no
    refine nv ?_
    simp only [ports]
    rw [ite_eq_right no]
    exact bl _ off
  have e1 : (ports j.A.M.L r).side dir = r.side dir := by simp only [ports]; exact ite_eq_left seen
  rw [e1]
  have ex : ∃ y, Ten.neighbor j.A.M.L j.A.M.B (atTime j.A.h u) x dir y := by
    by_contra no
    have : r.side dir = j.A.M.L.vacancy.vac := congrArg Prod.fst (Ten.port_of_absent j.A.M.L no)
    rw [this] at seen
    exact off seen.1
  obtain ⟨y,ny⟩ := ex
  have e2 : r.side dir = j.A.h y u := congrArg Prod.fst (Ten.port_of_neighbor j.A.M.L (j.ground.regular.legal u) ny)
  exact ⟨y,ny.2.2.1,congrArg (fun v => (j.cell v).2) e2⟩

/-- No cell of the strip holds a claim of a base which overlaps the row. -/
def alone (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop :=
  ∀ z' : ℤ, z' ≠ z → |z'-z| < (j.s.Q:ℤ)*j.s.B → ∀ k n, n ≤ N → ¬claim j z' k (date a n)

/-- An old arm cell: at most 12000 Q ages before the last. -/
def oldArm (j : Stage p d) (z : ℤ) (D : Bool) (k : ℤ) (t : Time) : Prop :=
  armAt j z D k t ∧ j.s.U-1 ≤ (atCell j.A ⟨pt j z k,t⟩).age.val+12000*j.s.Q

/-- No order to extend is due at an old arm cell or a member of the row, while the row is filled from the side against D. For a row
filled from the left this always holds; for a row filled from the right it says that nothing grows into it from the left. -/
def Tame (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop :=
  ∀ (k : ℤ) (dir : Bool) (n : ℕ), 0 ≤ k → k < j.s.Q → n ≤ N →
    oldArm j z D k (date a n) ∨ claim j z k (date a n) →
      ∀ g, ¬dueExt (j.readControl (pt j z k) (date a n)) dir g

/-- **No order to extend beats a row which was filled from the left.** -/
theorem tame_left : Tame j z a N true := by
  intro k dir n _ _ _ mx g due
  have less := due.1.2.2.1.1
  have wi := due.1.2.2.2.1
  change stronger dir (((front (j.readControl (pt j z k) (date a n))).side dir).wish (!dir)) _ at less
  rw [wi] at less
  have ck : ((front (j.readControl (pt j z k) (date a n))).center.kind = .growth true) ∨
      ((front (j.readControl (pt j z k) (date a n))).center.kind = .member) := mx.imp (fun h => h.1.1) fun h => h.1
  rcases ck with h|h <;> rw [h] at less <;> cases dir <;> cases g <;> revert less <;>
    simp [stronger,Fourteen.ext,Kind.strength]

/-- **Candidate rule R5.** No order to extend beats a growth cell to the left which is near its last age. -/
def lateSafe (j : Stage p d) : Prop :=
  ∀ (y : ℤ) (u : Time), (j.data y u).kind = .growth false → j.s.U-1 ≤ (j.data y u).core.val.age.val+12000*j.s.Q →
    ∀ dir g, ¬dueExt (j.readControl y u) dir g

theorem tame_right (S : lateSafe j) : Tame j z a N false := by
  intro k dir n _ _ _ mx g due
  rcases mx with h|h
  · exact S _ _ h.1.1 h.2 dir g due
  have less := due.1.2.2.1.1
  have wi := due.1.2.2.2.1
  change stronger dir (((front (j.readControl (pt j z k) (date a n))).side dir).wish (!dir)) _ at less
  rw [wi] at less
  rw [show (front (j.readControl (pt j z k) (date a n))).center.kind = .member from h.1] at less
  cases dir <;> cases g <;> revert less <;> simp [stronger,Fourteen.ext,Kind.strength]

theorem Tame.part {D : Bool} (T : Tame j z a N D) {r : ℕ} (rN : r+n ≤ N) : Tame j z (a+r) n D := fun k dir m k0 kQ mn mx g => by
  rw [date_shift] at mx ⊢
  exact T k dir (r+m) k0 kQ (by omega) mx g

theorem Tame.later {D : Bool} {u r : ℕ} (T : Tame j z (a+u) (N-u) D) (ur : u ≤ r) (rN : r+n ≤ N) : Tame j z (a+r) n D := by
  have h := T.part (r := r-u) (n := n) (by omega)
  rwa [Nat.add_assoc,show u+(r-u) = r by omega] at h

namespace Clean
variable (C : Clean j z a N)
include C

theorem site {k : ℤ} (k0 : -1 ≤ k) (kQ : k ≤ j.s.Q) : Site j (pt j z k) a N := by
  refine ⟨C.fund,C.warm,fun y hy v l h => ?_⟩
  rcases hy with rfl|⟨i,rfl⟩
  · exact C.tests k (by omega) (by omega) v l h
  cases i
  · rw [near_left]; exact C.tests _ (by omega) (by omega) v l h
  · rw [near_right]; exact C.tests _ (by omega) (by omega) v l h

/-- **No pin crosses an end of the row.** -/
theorem edge_pin {k : ℤ} (late : 2*highN j.s ≤ n) (nN : n ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (out : ¬SteadyBirth.inner j k dir)
    (c : claim j z k (date a n)) : ¬receives (cells (j.readControl (pt j z k) (date a n))) dir := by
  rintro ⟨pr,run,_⟩
  have ad : (j.readControl (pt j z k) (date a n)).adjacent dir = true := pr.1
  have sd : ((j.readControl (pt j z k) (date a n)).side dir).2 = j.data (Gap15.near j.A (pt j z k) dir) (date a n) :=
    (Stage.nearby (j := j) (x := pt j z k) (t := date a n) (i := dir) ad).2
  rw [near_mate] at sd
  have sb := pr.2
  have cm : (cells (j.readControl (pt j z k) (date a n))).center.kind = .member := c.1
  have ca : (cells (j.readControl (pt j z k) (date a n))).center.addr.val = k := c.2
  have ek : (cells (j.readControl (pt j z k) (date a n))).side dir = (j.data (pt j z (mate k dir)) (date a n)).repair.toCell :=
    congrArg (fun v : Control.D j.s => v.repair.toCell) sd
  have q2 := two_le j
  have same : sameWork (cells (j.readControl (pt j z k) (date a n))).center
      ((cells (j.readControl (pt j z k) (date a n))).side dir) dir := by
    rcases sb.2.2.1 with h|h
    · exact h
    · exfalso
      have h1 := h.address
      unfold index at h1
      have r0 := Int.emod_nonneg ((cells (j.readControl (pt j z k) (date a n))).side dir).addr.val (show (j.s.Q:ℤ) ≠ 0 by omega)
      have r1 := Int.emod_lt_of_pos ((cells (j.readControl (pt j z k) (date a n))).side dir).addr.val (show (0:ℤ) < j.s.Q by omega)
      rw [h1,ca,Int.emod_eq_of_lt k0 kQ] at r0 r1
      cases dir <;> simp only [SteadyBirth.inner,sign,Bool.false_eq_true,ite_false,ite_true] at out r0 r1 <;> omega
  have ad' := same.2.1
  have kg := same.2.2.1
  rw [ek] at sb ad' kg run
  rw [ca] at ad'
  have lv : (j.data (pt j z (mate k dir)) (date a n)).kind.live := sb.2.1
  have ng : (j.data (pt j z (mate k dir)) (date a n)).kind ≠ .germ := fun g => Kind.noConfusion (cm.symm.trans (kg.mpr g))
  have nm : (j.data (pt j z (mate k dir)) (date a n)).kind ≠ .member := by
    intro m
    have lg := legal_actor (j.cell (j.A.h (pt j z (mate k dir)) (date a n)))
    have m' : (j.cell (j.A.h (pt j z (mate k dir)) (date a n))).2.kind = .member := m
    have b : innerAddr j.s (j.data (pt j z (mate k dir)) (date a n)).repair.addr.val := by
      unfold Twelve.legal at lg
      have m'' : (actor (j.cell (j.A.h (pt j z (mate k dir)) (date a n)))).kind = .member := m'
      rw [m''] at lg
      exact lg
    unfold innerAddr at b
    have b' : 0 ≤ k+sign dir ∧ k+sign dir < j.s.Q := by rw [← ad']; exact b
    cases dir <;> simp only [SteadyBirth.inner,sign,Bool.false_eq_true,ite_false,ite_true] at out b' <;> omega
  have z0 := (C.site (k := mate k dir) (by cases dir <;> simp only [mate,Bool.false_eq_true,ite_false,ite_true] <;> omega)
    (by cases dir <;> simp only [mate,Bool.false_eq_true,ite_false,ite_true] <;> omega)).no_pin late nN ⟨lv,nm⟩ ng
  have r1 := run.1
  have z0' : ((j.data (pt j z (mate k dir)) (date a n)).repair.toCell).frozen.val = 0 := z0
  rw [z0'] at r1
  simp at r1

omit C in
/-- **No member beyond an end offers membership**, when no overlapping base has a claim. -/
theorem edge_offer {k : ℤ} (al : alone j z a N) (nN : n ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (out : ¬SteadyBirth.inner j k dir) :
    ¬Seventeen.offer (read (j.readControl (pt j z k) (date a n))) dir := by
  intro of
  have b := Control.room _ dir of
  have gv := of.1
  have m : ((j.readControl (pt j z k) (date a n)).side dir).2.kind = .member := gv.1
  obtain ⟨y,ny,sd⟩ := side_seen (j := j) (x := pt j z k) (u := date a n) (dir := dir) (by rw [m]; simp)
  have lg := gv.2.1
  have m' : (j.data y (date a n)).kind = .member := by rw [← sd]; exact m
  have lg' : ¬endCell (!dir) (j.data y (date a n)).repair.toHead := fun e => lg (.inl ⟨m,by
    change endCell (!dir) ((j.readControl (pt j z k) (date a n)).side dir).2.repair.toHead
    rw [sd]; exact e⟩)
  have B0 : 0 < j.s.B := by have := j.A.M.width; exact this
  have b1 : innerAddr j.s (Control.slot (j.readControl (pt j z k) (date a n)) dir) := b
  unfold Control.slot at b1
  have e3 : ((front (j.readControl (pt j z k) (date a n))).side dir).addr.val = (j.data y (date a n)).repair.addr.val :=
    congrArg (fun v : Control.D j.s => v.repair.addr.val) sd
  rw [e3] at b1
  generalize hr : (j.data y (date a n)).repair.addr.val = r at b1
  unfold innerAddr at b1
  have r0 : 0 ≤ r ∧ r < j.s.Q := by
    have lg2 := legal_actor (j.cell (j.A.h y (date a n)))
    have m'' : (actor (j.cell (j.A.h y (date a n)))).kind = .member := m'
    unfold Twelve.legal at lg2
    rw [m''] at lg2
    rw [← hr]
    exact lg2
  refine al (y-r*j.s.B) ?_ ?_ r n nN ⟨?_,?_⟩
  · intro e
    unfold Ten.nearSide pt at ny
    cases dir <;> simp only [SteadyBirth.inner,sign,Bool.false_eq_true,ite_false,ite_true] at out ny b1
    · have : k = 0 := by omega
      subst this
      nlinarith
    · have : k = (j.s.Q:ℤ)-1 := by omega
      subst this
      nlinarith
  · unfold Ten.nearSide pt at ny
    rw [abs_lt]
    cases dir <;> simp only [SteadyBirth.inner,sign,Bool.false_eq_true,ite_false,ite_true] at out ny b1
    · have : k = 0 := by omega
      subst this
      constructor <;> nlinarith
    · have : k = (j.s.Q:ℤ)-1 := by omega
      subst this
      constructor <;> nlinarith
  · have : pt j (y-r*j.s.B) r = y := by unfold pt; ring
    rw [this]; exact m'
  · have : pt j (y-r*j.s.B) r = y := by unfold pt; ring
    rw [this]; exact hr

/-- **The outside conditions of a row which is filled from one side**, when no overlapping base has a claim. -/
theorem shore {D : Bool} (T : Tame j z a N D) (al : alone j z a N) (rN : 2*highN j.s ≤ N)
    (old : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → j.s.U-1 ≤ (atCell j.A ⟨pt j z k,date a (2*highN j.s)⟩).age.val+12000*j.s.Q) : Shore j z (a+2*highN j.s) (N-2*highN j.s) D := by
  refine ⟨fun k dir n k0 kQ out nN c => ?_,fun k dir n k0 kQ out nN lv nm => ?_,fun k dir n k0 kQ out nN mx g => ?_⟩
  · rw [date_shift] at c ⊢
    exact C.edge_pin (by omega) (by omega) k0 kQ out c
  · rw [date_shift]
    exact edge_offer al (by omega) k0 kQ out
  · rw [date_shift]
    refine T k dir _ k0 kQ (by omega) ?_ g
    rcases mx n le_rfl with ar|c
    swap
    · rw [date_shift] at c
      exact .inr c
    rw [date_shift] at ar
    have H1 := highN_pos j
    have W := C.watched
    have all : ∀ i, 2*highN j.s ≤ i → i ≤ 2*highN j.s+n → armAt j z D k (date a i) := fun i i1 i2 => by
      have at' (q : ℕ) (q1 : 2*highN j.s ≤ q) (q2 : q ≤ 2*highN j.s+n) : mixedAt j z D k (date a q) := by
        have := mx (q-2*highN j.s) (by omega)
        rwa [date_shift,show 2*highN j.s+(q-2*highN j.s) = q by omega] at this
      refine (at' i i1 i2).resolve_right fun c => ?_
      exact ar.not_claim (W.claim_on i2 (by omega) k0 kQ c fun q q1 q2 => (at' q (by omega) q2).elim (fun x => x.live) fun x => x.live)
    exact .inl ⟨ar,(old k k0 kQ).trans (Nat.add_le_add_right (W.arm_ages (by omega) (by omega) k0 kQ all) _)⟩

end Clean
end
end Gacs.Paper.SteadyBirth
