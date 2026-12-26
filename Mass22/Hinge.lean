module

public import Mass22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Hinge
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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

theorem hinge (last : LastStamp j o c v) (first : FirstGap j o c r v) :
    candidate j.r j.h o r := by
  by_contra fail
  have cr : c < r := first.after.lt_of_ne (by intro eq; exact fail (eq ▸ last.stamp.1))
  obtain ⟨k,hk⟩ := grid_candidate _ _ _ j.gridline last.stamp.1
  have cf : (k:Time) ≤ ⌊r⌋₊ := by
    exact Nat.cast_le.mpr ((Nat.le_floor_iff zero_le).mpr (hk ▸ cr.le))
  have lt : (⌊r⌋₊:Time) ≤ r := Nat.floor_le zero_le
  let n := ⌊r⌋₊-1
  have prior : (⌊r⌋₊:Time) = r := by
    refine le_antisymm lt (first.first _ (hk ▸ cf) ⟨last.recent.trans (add_le_add_left (hk ▸ cf) _),
      (add_le_add_left lt _).trans first.finish,?_⟩)
    intro t lo hi stamp
    obtain ⟨m,rfl⟩ := grid_candidate _ _ _ j.gridline stamp
    exact first.gap _ (lt_of_not_ge fun le => lo.not_ge (Nat.cast_le.mpr
      ((Nat.le_floor_iff zero_le).mpr le))) (hi.trans_le (add_le_add_left lt _)) stamp
  have step : k < ⌊r⌋₊ := by exact Nat.cast_lt.mp (show (k:Time) < ⌊r⌋₊ from hk.symm ▸ prior.symm ▸ cr)
  have cn : c ≤ (n:Time) := hk ▸ (Nat.cast_le.mpr (show k ≤ n by unfold n;omega))
  have nr : (n:Time) < r := (Nat.cast_lt.mpr (show n < ⌊r⌋₊ by unfold n;omega)).trans_eq prior
  apply nr.not_ge
  refine first.first n cn ⟨last.recent.trans (add_le_add_left cn _),
    (add_le_add_left nr.le _).trans first.finish,?_⟩
  intro t a b cap
  obtain ⟨m,rfl⟩ := grid_candidate _ _ _ j.gridline cap
  have le : r ≤ (m:Time) := by
    rw [←prior]
    have := Nat.cast_lt.mp a
    exact Nat.cast_le.mpr (by unfold n at this;omega)
  rcases le.eq_or_lt with eq|after
  · exact fail (eq.symm ▸ cap)
  exact first.gap _ after (b.trans_le (add_le_add_left nr.le _)) cap


end
end Gacs.Paper.Frontier.Cradle.Glass.Hinge

