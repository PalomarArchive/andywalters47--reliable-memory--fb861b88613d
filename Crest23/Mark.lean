module

public import Dawn22.Result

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


theorem Mark.stepBack (m : Mark j o x v k)
    (cap : k < 2*j.s.Q) (read : PhysicalRead j.A x u v) : Mark j o x u (k+1) := by
  have edge := m.edge
  have room : 2*j.s.Q ≤ j.s.U := by
    have eq : j.s.stop + 4*j.s.Q = j.s.U := rfl
    omega
  have high : j.s.U-2*j.s.Q < (j.data x v).core.val.age.val := by omega
  obtain ⟨mem,same,flag,age⟩ := Shut.actual read m.home.2 m.flag high
  have home : belonging j.A o x u := by
    refine ⟨?_,mem⟩
    change x - (j.data x u).core.val.addr.val*j.s.B = o
    rw [same]
    exact m.home.1
  refine ⟨home,flag,?_⟩
  rcases age with upper|rev
  · omega
  exact (Bool.noConfusion (m.flag.symm.trans (Dawn.actual read mem m.home.2 rev.1)))

/-- Two hundred trillion dwells cost at most a quadrillion in the backward mark count. -/
theorem Mark.shortBack (m : Mark j o x u k) (size : k+1000000000000000 < 2*j.s.Q)
    (short : u ≤ l+200000000000000*j.s.high)
    (run : MemberRun j.A x a u) (low : l ≤ a) :
    ∃ n, n ≤ k+1000000000000000 ∧ Mark j o x a n := by
  have span : u ≤ a + ((200000000000000:ℕ):Time)*j.s.high := by
    push_cast
    exact short.trans (add_le_add_left low _)
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span run grid span
  have large : k+grid.n < 2*j.s.Q := by omega
  have reverse (i : ℕ) (time : i ≤ grid.n) (k : ℕ) (lim : k+i < 2*j.s.Q)
      (seen : Mark j o x (grid.date i) k) : Mark j o x (grid.date 0) (k+i) := by
    induction i generalizing k with
    | zero => exact seen
    | succ i ih =>
      rw [show k+i.succ = k+1+i by omega]
      refine ih (Nat.le_of_succ_le time) (k+1) (by omega) ?_
      by_cases same : j.A.h x (grid.date (i+1)) = j.A.h x (grid.date i)
      · exact seen.change same.symm (Nat.le_succ _)
      obtain ⟨z,read,equal⟩ := PairGrid.active (A:=j.A) grid run time same
      exact (seen.stepBack (by omega) read).change equal.symm le_rfl
  refine ⟨k+grid.n,by omega,?_⟩
  have result := reverse grid.n le_rfl k large (by rw [grid.last];exact m)
  rwa [grid.first] at result

/-- On this guarded interval, even a previous break in membership is impossible. -/
theorem Mark.shortOrigin (m : Mark j o x u k) (init : j.startBirth)
    (size : k+1000000000000000 < 2*j.s.Q)
    (short : u ≤ l+200000000000000*j.s.high)
    (span : l ≤ u) (safe : ∀ v ∈ Set.Icc l u, Fourteen.guard j.M j.h x v true) :
    ∃ n, n ≤ k+1000000000000000 ∧ Mark j o x l n := by
  by_cases full : ∀ v ∈ Set.Icc l u, Seventeen.member j.A x v
  · exact m.shortBack size short ⟨j.ground,span,full,safe⟩ le_rfl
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
  obtain ⟨n,cap,mark⟩ := m.shortBack size short run now.le
  obtain ⟨w,read,eq⟩ := Debit.first_read init (safe _ ⟨now.le,paid⟩) found mark.home.2
  have prior := mark.stepBack (cap.trans_lt size) read
  exact (found (prior.change eq.symm le_rfl).home.2).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Recall
