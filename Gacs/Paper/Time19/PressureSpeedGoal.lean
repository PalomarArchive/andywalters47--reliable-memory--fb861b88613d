module

public import Gacs.Paper.Time19.PressureExactRow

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

def drift (s : Level) (z : Address s) := |z.val-center s|.toNat

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
