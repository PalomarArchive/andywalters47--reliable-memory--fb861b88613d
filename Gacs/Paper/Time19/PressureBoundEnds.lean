module

public import Gacs.Paper.Time19.PressureSpeedGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}
variable {q t : Time}

theorem driftStep {z z' : Address s} (pos : z'.val = z.val+sign r) :
    drift s z ≤ drift s z' + 1 := by
  unfold drift
  have h := abs_le.mp (le_refl |z'.val-center s|)
  have h' : |z.val-center s| ≤ |z'.val-center s|+1 := by
    rw [abs_le]
    cases r <;> simp [sign] at pos <;> omega
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
