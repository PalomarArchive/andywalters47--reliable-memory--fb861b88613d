module

public import Onset22.Strip

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Onset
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



theorem grid (j : MachineStage g) (o : ℤ) (t : Time) :
    fullHeat j o t ↔ fullHeat j o ⌊t⌋₊ := by
  have eq (i : ℕ) : heated j o t i ↔ heated j o ⌊t⌋₊ i := by
    let x := pitch j o i
    let hot := fun r : Time =>
      (Twelve.origin x (j.data x r).core.val.toHead = o ∧ (j.data x r).kind = .member) ∧
        j.s.Q ≤ 8*Phase.dist (j.data x r).core.val.age
    change hot t ↔ hot ⌊t⌋₊
    unfold hot Stage.data
    rw [j.gridline x t]
  exact ⟨fun h i site => (eq i).mp (h i site),fun h i site => (eq i).mpr (h i site)⟩

/-- Take the last failed whole grid row. At its successor, the
failed pitch is occupied and has only just crossed the lower threshold. -/
theorem Strip.cross (f : Strip j e b z q) (cold : ¬fullHeat j e.x ⌈start j q⌉₊)
    (late : start j q+1 ≤ a) (done : a ≤ e.v) (last : peak j e.x a) :
    ∃ u i, start j q ≤ u ∧ u ≤ a ∧ Dusk.Bulk j.s i ∧
      8*posAge j (pitch j e.x i) u ≤ j.s.Q+8000000 ∧
      ∀ t ∈ Set.Icc u a, fullHeat j e.x t := by
  let P (n : ℕ) := start j q ≤ (n:Time) ∧ ¬fullHeat j e.x n
  let m := Nat.findGreatest P ⌊a⌋₊
  have ready : P ⌈start j q⌉₊ := ⟨Nat.le_ceil _,cold⟩
  have cap : (⌈start j q⌉₊:Time) ≤ a := (Nat.ceil_lt_add_one zero_le).le.trans late
  have prev : P m := Nat.findGreatest_spec (P:=P) (Nat.le_floor cap) ready
  have lt : m < ⌊a⌋₊ := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (P:=P) _) ?_
    intro eq
    exact prev.2 (eq.symm ▸ (grid j e.x a).mp last.heat)
  let u := (m:Time)+1
  have ua : u ≤ a := by
    have fit := (Nat.cast_le (α:=Time)).mpr (show m+1 ≤ ⌊a⌋₊ from lt)
    rw [Nat.cast_succ] at fit
    exact fit.trans (Nat.floor_le zero_le)
  have early : start j q ≤ u := prev.1.trans le_self_add
  have all (t : Time) (date : t ∈ Set.Icc u a) : fullHeat j e.x t := by
    apply (grid j e.x t).mpr
    by_contra no
    have mt : m+1 ≤ ⌊t⌋₊ := Nat.le_floor (by rw [Nat.cast_succ];exact date.1)
    have found : P ⌊t⌋₊ := ⟨prev.1.trans (Nat.cast_le.mpr (Nat.le_of_succ_le mt)),no⟩
    exact (Nat.not_succ_le_self m) (mt.trans (Nat.le_findGreatest (Nat.floor_mono date.2) found))
  have missing := prev.2
  unfold fullHeat at missing
  push Not at missing
  obtain ⟨i,inside,lost⟩ := missing
  have first := all u ⟨le_rfl,ua⟩ i inside
  have width : u ≤ (m:Time)+Pace.block j := add_le_add_right (Pace.unitBlock j) _
  obtain ⟨mem,_,mono,step⟩ := f.rate inside early (ua.trans done) first
    m u le_self_add (ua.trans done) width le_self_add width
  have low : ¬j.s.Q ≤ 8*Phase.phase j (pitch j e.x i) m := fun h => lost ⟨mem,h⟩
  have high := first.2
  change ¬j.s.Q ≤ 8*min (posAge j (pitch j e.x i) m) (j.s.U-posAge j (pitch j e.x i) m) at low
  change j.s.Q ≤ 8*min (posAge j (pitch j e.x i) u) (j.s.U-posAge j (pitch j e.x i) u) at high
  exact ⟨u,i,early,ua,inside,by omega,all⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Onset
