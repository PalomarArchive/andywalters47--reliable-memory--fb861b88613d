module

public import Gacs.Paper.Time19.PressureEffortFloor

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
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem leadTime : LeadTime := by
  intro seed g e c b ok k mid a early core
  have st := ok.clear.stay seed ok.cap core early le_rfl
  have bill := effortFloor seed g e c b ok k mid a early core k st
  have count := ok.few seed mid
  have earlier := agesForward seed ok.cap ok.clear core early
  have dist : drift e.j.s k = 0 := by unfold drift;rw [mid];simp
  have price : effort e c k b+p₁+1 ≤ p₁*((datedAge e c k b - datedAge e c k a) +
      (2*sizeAt e c k b+4) + datedAge e c k a) := by
    unfold effort
    rw [dist]
    simp only [show p₁ = 132 by rfl]
    omega
  apply le_of_add_le_add_right
  refine bill.trans ?_
  calc
    _ ≤ a + ((p₁*((datedAge e c k b - datedAge e c k a) + (2*sizeAt e c k b+4) +
        datedAge e c k a):ℕ):Time)*e.j.s.high :=
      add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr price) zero_le) _
    _ = _ := by
      unfold ageTime
      simp only [Nat.cast_add,Nat.cast_mul]
      ring

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
