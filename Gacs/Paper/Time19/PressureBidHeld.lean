module

public import Gacs.Paper.Time19.PressureHoldAge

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
variable {y : ℤ} {r : Bool} {q : Time}

theorem nearGuard (space : near (installed g).plan e.j.n e.x y) :
    coreGuard (installed g).plan e.j.n e.x y := by
  have pos : 0 < big (installed g).plan e.j.n := by
    exact_mod_cast (scales_pos (installed g).plan.large (e.j.n+1)).1
  unfold near at space
  rw [coreGuard,abs_le]
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
