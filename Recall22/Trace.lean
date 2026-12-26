module

public import Recall22.Mark

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recall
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


/-- Span estimates also cover the clipped first switch. -/
theorem Mark.retreat (m : Mark j o x u 1) (path : Path j o x z w l)
    (short : 8*u ≤ 8*l+halfRead j.s) (late : u ≤ w+100000000000000*j.s.high)
    (run : MemberRun j.A x a u) (low : l ≤ a) :
    ∃ k, 2*k < j.s.Q ∧ Mark j o x a k := by
  let n := j.s.Q/8+1
  have paid : halfRead j.s ≤ (8*(n:Time))*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show j.s.Q ≤ 8*n by unfold n;omega)) zero_le
  have span : u ≤ a + (n:Time)*j.s.high := by
    rify at paid short low ⊢
    linarith only [paid,short,low]
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid span
  have large : 2*(1+grid.n) < j.s.Q := by
    have width := stockWidth j
    unfold n at cap
    omega
  have reverse (i : ℕ) (time : i ≤ grid.n) (k : ℕ) (lim : 2*(k+i) < j.s.Q)
      (seen : Mark j o x (grid.date i) k) : Mark j o x (grid.date 0) (k+i) := by
    induction i generalizing k with
    | zero => exact seen
    | succ i ih =>
      rw [show k+i.succ = k+1+i by omega]
      refine ih (Nat.le_of_succ_le time) (k+1) (by omega) ?_
      by_cases same : j.A.h x (grid.date (i+1)) = j.A.h x (grid.date i)
      · exact seen.change same.symm (Nat.le_succ _)
      obtain ⟨z,read,equal⟩ := PairGrid.active (A:=j.A) grid run time same
      have first : a < grid.date (i+1) :=
        (grid.point (i:=i) (Nat.le_of_succ_le time)).1.trans_lt (grid.strict _ _ (Nat.lt_succ_self _) time)
      have last := (grid.point (i:=i+1) time).2.1
      exact (seen.pull path (low.trans_lt first) (last.trans late) (by omega) read).change equal.symm le_rfl
  refine ⟨_,large,?_⟩
  have result := reverse grid.n le_rfl 1 large (by rw [grid.last];exact m)
  rwa [grid.first] at result

/-- From any guarded subinterval recover the actual same-address
marked home member at its start, strictly above U − Q/2. -/
theorem Mark.origin (m : Mark j o x u 1) (init : j.startBirth) (path : Path j o x z w l)
    (short : 8*u ≤ 8*l+halfRead j.s) (late : u ≤ w+100000000000000*j.s.high)
    (span : l ≤ u) (safe : ∀ v ∈ Set.Icc l u, Fourteen.guard j.M j.h x v true) :
    ∃ k, 2*k < j.s.Q ∧ Mark j o x l k := by
  by_cases full : ∀ v ∈ Set.Icc l u, Seventeen.member j.A x v
  · exact m.retreat path short late ⟨j.ground,span,full,safe⟩ le_rfl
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
  obtain ⟨n,cap,mark⟩ := m.retreat path short late run now.le
  obtain ⟨w,read,eq⟩ := Debit.first_read init (safe _ ⟨now.le,paid⟩) found mark.home.2
  have prior := mark.pull path now (paid.trans late) cap read
  exact (found (prior.change eq.symm le_rfl).home.2).elim

theorem no_duplicate (init : j.startBirth) (no : ¬MarkedReverse j o z w)
    (one : Debit.Loss j o i a b) (two : Debit.Loss j o i u v)
    (first : z ≤ w) (start : w ≤ a) (after : b ≤ u)
    (short : 8*u ≤ 8*z+halfRead j.s) (late : u ≤ w+100000000000000*j.s.high)
    (safe : ∀ p ∈ Set.Icc b u, Fourteen.guard j.M j.h (pitch j o i) p true) : False := by
  have old := start.trans one.read.before.le
  have path : Path j o (pitch j o i) z w b :=
    ⟨no,first.trans old,.inr ⟨old,one.gone⟩⟩
  have cap := short.trans (add_le_add_left (mul_le_mul_of_nonneg_left path.start
    (show (0:Time) ≤ 8 from zero_le)) _)
  obtain ⟨_,_,mark⟩ := (from_loss two).origin init path cap late after safe
  exact one.gone mark.home.2

end
end Gacs.Paper.Frontier.Cradle.Glass.Recall
