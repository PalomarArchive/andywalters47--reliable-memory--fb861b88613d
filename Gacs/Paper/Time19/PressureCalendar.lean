module

public import Gacs.Paper.Time19.PressureSoon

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

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}
variable {n k : ℕ} {z : Visit}

def bill (f : Layout) (n i : ℕ) : Time :=
  (SelfOrg.start f n + Eleven.upper f.R n + i*duration f n:ℕ)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
