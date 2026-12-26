module

public import Gacs.Paper.Time19.PressurePairs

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

def earlierPair (e : Round g) (c : ℤ) (i k : Address e.j.s) (r : Bool) (b : Time) :=
  ∀ t, ⌊t⌋₊ < ⌊b⌋₊ → t ≤ b → stands e c i t → closer e c i k r t → inStep e c i k t

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
