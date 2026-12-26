module

public import Gacs.Paper.S17.FirstPeriod

/-! §19.5 to §20.2. The full-period midpoint supplies both protected clock readings. -/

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

/-- Any protected pitch is within 76 ages of the midpoint,
independently of the direction of the first update. -/
theorem slot_limits (m : members j.r j.h e.y t) (side : Bool) :
    e.reading side t ≤ (stateRow j.r j.h e.y t (j.s.Q/2)).age.val + 76 ∧
    (stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤ e.reading side t + 76 := by
  have w := (stages j.s).1
  let k := slot j side false 0
  have on : k < j.s.Q := (slot_address j side false (Nat.zero_le _)).2
  have hi : j.s.Q/2 < j.s.Q := by omega
  have cut : k ≤ j.s.Q/2 + 76 ∧ j.s.Q/2 ≤ k+76 := by
    unfold k slot center
    split_ifs <;> omega
  unfold reading
  rw [←e.ray_zero side false,e.ray_address side false (show 0 ≤ Twelve.reach by omega)]
  exact ⟨pitch_distance m.2.1 hi k on cut.2 cut.1,
    pitch_distance m.2.1 on _ hi cut.1 cut.2⟩

/-- A fresh low row leaves room both for the initial observation
and for the full pin-clearance payment. -/
theorem slot_young (room : 400000000 ≤ j.s.plan.R)
    (stamp : captures j.r j.h e.y t) (side : Bool) :
    e.reading side t + 2*4223 ≤ j.s.Q := by
  have full : 400000000 ≤ j.s.Q := room.trans (Nat.le_self_pow (by omega) _)
  have bound := stamp.2.1.now.2
  change 4*(stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤ 3*j.s.Q at bound
  have q := (e.slot_limits stamp.2.1.now.1 side).1
  omega

/-- A genuinely late observation puts either protected pitch
in the terminal band used by the period theorem. -/
theorem slot_late (row : members j.r j.h e.y t) (high : highRow j.r j.h e.y t)
    (side : Bool) : j.s.U ≤ e.reading side t + j.s.Q := by
  have w := broad j.s
  have near := (e.slot_limits row side).2
  change 4*j.s.U ≤ 4*(stateRow j.r j.h e.y t (j.s.Q/2)).age.val + 3*j.s.Q at high
  omega

end Stage.Closed

end
end Gacs.Paper.Frontier
