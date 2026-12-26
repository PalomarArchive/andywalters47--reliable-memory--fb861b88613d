module

public import Gacs.Paper.S17.WholeJoint
public import Gacs.Paper.S17.LaneDuration
public import Gacs.Paper.S17.LaneSnapshots

/-! §20.2. The guarded clock duration from an initial row up to the first missing member date. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage.Closed
open Fifteen
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed) {side : Bool}

/-- The active column is strictly interior even after taking the
integer representative of its offset. -/
theorem strict_slot (j : Stage p d) (side : Bool) :
    0 < slot j side false 0 ∧ slot j side false 0 + 1 < j.s.Q := by
  have w := (stages j.s).1
  unfold slot center
  split_ifs <;> omega

/-- The actual chosen clock and this pitch of the dated row coincide. -/
theorem center_below (q : e.reading side t + j.s.Q < j.s.U) :
    j.belowAt e.y (slot j side false 0) t := by
  unfold reading at q
  rw [←e.ray_zero side false,e.ray_address side false (show 0 ≤ Twelve.reach by omega)] at q
  exact q

end Stage.Closed

end
end Gacs.Paper.Frontier
