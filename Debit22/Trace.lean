module

public import Debit22.Mark

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit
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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain


/-- Recover the real input at the very first member switch, including
the case when no earlier live letter is available as a premise. -/
theorem first_read (start : j.startBirth) {m : ℕ}
    (guard : Fourteen.guard j.M j.h x ((m:Time)+1) true)
    (former : (atCell j.A ⟨x,(m:Time)⟩).kind ≠ .member)
    (next : (atCell j.A ⟨x,(m:Time)+1⟩).kind = .member) :
    ∃ w, PhysicalRead j.A x w ((m:Time)+1) ∧ j.h x w = j.h x (m:Time) := by
  let z := x
  let y := (m:Time)+1
  have born : (j.data z y).kind = .member := next
  have up : (j.data z y).kind.live := by simp [born,Kind.live]
  have diff : j.h z y ≠ j.h z (m:Time) := by
    intro eq
    change (j.cell (j.h z y)).2.kind = .member at born
    rw [eq] at born
    exact former born
  obtain ⟨s,ms,sy,fired⟩ := change_between j.ground.regular.right
    (show (m:Time) ≤ y from le_self_add) diff
  have sw : switch j.h z y := by
    obtain ⟨k,rfl⟩ := switches_integer j.gridline fired
    have li : m < k := Nat.cast_lt.mp ms
    have hs : k ≤ m+1 := Nat.cast_le (α:=Time) |>.mp (by simpa [y] using sy)
    rwa [show y = (k:Time) by rw [show k=m+1 by omega,Nat.cast_add,Nat.cast_one]]
  have notFirst : ¬Control.firstRead (j.data z y) := fun h => up.2 h.1
  have on : j.present z y := ((Assembly.receiver.design g).present _ _).mpr up.1
  obtain ⟨r,stamp,pair,present,_,_⟩ := Stage.trace_old start guard sw on notFirst
  obtain ⟨e,rq,lag,short,seen,act⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp pair present guard
  have cut : r ≤ (m:Time) := by
    obtain ⟨u,rfl⟩ := switches_integer j.gridline stamp
    have lt : u < m+1 := Nat.cast_lt (α:=Time) |>.mp (by simpa [y] using pair.1)
    exact Nat.cast_le.mpr (by omega)
  have same : j.h z (m:Time) = j.h z r :=
    throughout j.ground.regular.right pair cut (by simp)
  change j.h z e = j.h z r at seen
  have before : e < y := (lt_add_of_pos_right _ (div_pos j.M.P.pos (by norm_num) :
    0 < j.M.P.lower/4)).trans_le lag
  refine ⟨e,⟨before,short,act,?_,?_⟩,seen.trans same.symm⟩
  · exact fun _ first stop => (throughout j.ground.regular.right pair
      (rq.le.trans first) stop).trans seen.symm
  exact fun w h₁ h₂ sw => h₂.not_ge (pair.2.2 w (rq.trans h₁) sw)

/-- A guard at the left endpoint is used for the member interval,
while the import exclusion itself is needed only after that endpoint. -/
theorem Mark.origin (m : Mark j o x u 1) (init : j.startBirth) (no : ¬ShortImport j o b)
    (early : b-2*j.s.high ≤ l) (late : u ≤ b+70000000000000*halfRead j.s)
    (span : l ≤ u) (safe : ∀ v ∈ Set.Icc l u, Fourteen.guard j.M j.h x v true) :
    belonging j.A o x l := by
  by_cases full : ∀ v ∈ Set.Icc l u, Seventeen.member j.A x v
  · obtain ⟨_,_,prior⟩ := m.retreat no early late ⟨j.ground,span,full,safe⟩
    exact prior.home
  push Not at full
  obtain ⟨c,⟨lc,soon⟩,off⟩ := full
  have old := m.home
  have tick (q : Time) : atCell j.A ⟨x,q⟩ = atCell j.A ⟨x,⌊q⌋₊⟩ :=
    congrArg (fun m => (j.cell m).2.core.val) (j.gridline x q)
  let P (k : ℕ) := (atCell j.A ⟨x,(k:Time)⟩).kind ≠ .member
  have bad : P ⌊c⌋₊ := by unfold P;rw [←tick c];exact off
  let k := Nat.findGreatest P ⌊u⌋₊
  have found : P k := Nat.findGreatest_spec (P:=P) (Nat.floor_mono soon) bad
  have index : ⌊c⌋₊ ≤ k := Nat.le_findGreatest (Nat.floor_mono soon) bad
  have prev : k < ⌊u⌋₊ := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (P:=P) _) ?_
    intro eq
    apply found
    rw [eq,← tick u]
    exact old.2
  have paid : (k:Time)+1 ≤ u := by
    simpa using (Nat.cast_le (α:=Time) |>.mpr (Nat.succ_le_of_lt prev)).trans (Nat.floor_le zero_le)
  have begun : c < (k:Time)+1 := (Nat.lt_floor_add_one c).trans_le
    (add_le_add_left (Nat.cast_le.mpr index) _)
  have last (z : Time) (hz : z ∈ Set.Icc ((k:Time)+1) u) : Seventeen.member j.A x z := by
    by_contra notMem
    have f : P ⌊z⌋₊ := by unfold P;rw [←tick z];exact notMem
    have newer : k+1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz.1)
    exact (not_le_of_gt (Nat.lt_succ_self _)) (newer.trans (Nat.le_findGreatest (Nat.floor_mono hz.2) f))
  have now := lc.trans_lt begun
  have run : MemberRun j.A x ((k:Time)+1) u :=
    ⟨j.ground,paid,last,fun z date => safe z ⟨now.le.trans date.1,date.2⟩⟩
  obtain ⟨n,cap,mark⟩ := m.retreat no (early.trans now.le) late run
  obtain ⟨w,read,eq⟩ := first_read init (safe _ ⟨now.le,paid⟩) found mark.home.2
  have endAt : (k:Time)+1 ≤ b+80000000000000*halfRead j.s :=
    paid.trans (late.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  have prior := mark.pull no (early.trans_lt now) endAt cap read
  exact (found (prior.change eq.symm le_rfl).home.2).elim

/-- Once the post-strike dry strip starts, a second loss charged
at the same pitch would require a short mark to enter that pitch. -/
theorem no_duplicate (route : Spring.Route j e c X z x b)
    (no : ¬ShortImport j e.x b) (chosen : Pick j e.x b z e.v q n)
    (one : Loss j e.x i u v) (two : Loss j e.x i w t)
    (first : q+1 ≤ u) (after : v ≤ w)
    (late : w ≤ b+70000000000000*halfRead j.s) (done : w ≤ e.v) : False := by
  have start : max b z+250000*j.s.high ≤ v :=
    chosen.after.trans (le_self_add.trans (first.trans one.read.before.le))
  have bv : b ≤ v := (le_max_left _ _).trans (le_self_add.trans start)
  apply one.gone
  refine (two.mark.origin route.init no (tsub_le_self.trans bv) late after ?_).2
  intro p date
  have ready : z+40*j.s.high+7*j.s.high < p := by
    have base := (add_le_add_left (le_max_right _ _) _).trans start
    have endAt := date.1
    have pos := Damage.positive j.s
    rify at base endAt pos ⊢;linarith only [base,endAt,pos]
  exact (Damage.side_test route.cluster.dry one.site (x:=pitch j e.x i)
    (y:=pitch j e.x i) (by simp) (by simp) ready (date.2.trans done)).2

end
end Gacs.Paper.Frontier.Cradle.Glass.Debit
