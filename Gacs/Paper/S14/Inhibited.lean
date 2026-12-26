module

public import Gacs.Paper.S14.Tiled

/-! Repeating the local example over full colonies
introduces no source of exposure at the seams. The
clock and signal conclusions apply at arbitrary age. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (a : Age s) (n : ℕ) (z : ℤ)

/-- The ramp stops far enough from the boundary
that the Frozen track read from the wrapped colony
is identical to the formal unwrapped neighbor. -/
theorem wraps_blank (j : Bool) :
    ramp n (localCoord s (z+sign j)) = ramp n (localCoord s z+sign j) := by
  unfold localCoord
  rw [tile_step]
  by_cases b : residueAt s z = endAddr s j
  · rw [b,ite_eq_left rfl]
    have h := (stages s).1
    apply Subtype.ext
    cases j <;> simp only [ramp,lit,endAddr,center,sign,reach,delta,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> omega
  · rw [ite_eq_right b,add_sub_right_comm]

/-- One wrong field per colony suffices to start
the profile. Each input at later calls gives the
specified next value by the written Freeze rule. -/
theorem tile_signal (w : Counter coolTime)
    (l : n = 0 → localCoord s z = 0 → w.val ≠ 1) :
    (freeze (tiled a n z) w).1 = (tile a (n+1) z).frozen := by
  rw [freeze_propagates _ _ (tile_unexposed _ _ _)]
  change (freezeRaw (ramp n (localCoord s (z+sign false))) (ramp n (localCoord s z))
    (ramp n (localCoord s (z+sign true))) w).1 = ramp (n+1) (localCoord s z)
  rw [wraps_blank,wraps_blank,show sign false = -1 by rfl,← sub_eq_add_neg]
  exact ramp_step _ _ _ l

/-- Every noncentral cell has an inward sibling,
including the two colony ends. -/
theorem tile_inward (h : localCoord s z ≠ 0) :
    ∃ j, paired (tiled a n z) j ∧
      ahead ((tiled a n z).side j) (tiled a n z).center := by
  let j := decide (residueAt s z < center s)
  have i := (tile_data a n z).2.2.2
  have p := (stages s).1
  unfold localCoord at h
  have l : residueAt s z ≠ endAddr s j := by
    unfold innerAddr at i
    by_cases b : residueAt s z < center s
    · simp only [endAddr,j,decide_eq_true b,ite_true]
      unfold center at b; omega
    · simp only [endAddr,j,decide_eq_false b,Bool.false_eq_true,ite_false]
      unfold center at b; omega
  refine ⟨j,tile_pair _ _ _ _ l,?_⟩
  change |(tile a n (z+sign j)).addr.val-center s| < |(tile a n z).addr.val-center s|
  rw [(tile_data _ _ _).1,(tile_data _ _ _).1,tile_step,ite_eq_right l]
  by_cases b : residueAt s z < center s
  · simp only [j,decide_eq_true b,sign,ite_true]
    rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
    omega
  · simp only [j,decide_eq_false b,sign,Bool.false_eq_true,ite_false]
    rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
    omega

/-- Neither of the age writes 13.3 and 14.23
changes the member at any position, with arbitrary
counter phase and measured depths. -/
theorem tile_clocks (w : Counter p₁) (d : Bool → Depth) :
    (march (tiled a n z) w).1 = tile a n z ∧
    healSync (tiled a n z) d = tile a n z := by
  refine ⟨?_,equal_ages _ _ (fun _ => rfl)⟩
  by_cases m : localCoord s z = 0
  · apply Thirteen.stationary
    left
    change (ramp n (localCoord s z)).val ≠ 0
    rw [m,(ramp_origin _ 0).2]; decide
  obtain ⟨j,p,q⟩ := tile_inward a n z m
  have k := cannot_lead s _ _ q p rfl
  change (march (tiled a n z) w).1 = (tiled a n z).center
  simp [march,k]

end
end Gacs.Paper.Fourteen
