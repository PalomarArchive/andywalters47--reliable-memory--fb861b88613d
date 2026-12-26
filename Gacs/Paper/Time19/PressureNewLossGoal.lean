module

public import Gacs.Paper.Time19.PressureEngaged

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

def EngagedStill : Prop :=
  Seeded → ∀ g (e : Round g) c b, Ordered e c b → ∀ k, stands e c k b →
    k.val = center e.j.s → ∀ u ≤ b, b ≤ u+5*e.j.s.high →
    stands e c k u → gGrowing (col e.j c k.val u).core.val →
    sizeAt e c k b = sizeAt e c k u

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
