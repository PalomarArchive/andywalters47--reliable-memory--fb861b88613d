module

public import Gacs.Paper.Time19.PressureLoss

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

variable {s : Level}

def proper (d : D s) :=
  d.core.val.stageStart.val ≤ d.core.val.stageEnd.val ∧
  (d.core.val.age.val + 1 < threshold d →
    d.core.val.stageEnd.val = d.core.val.stageStart.val + s.plan.R*d.core.val.size.val) ∧
  0 < d.core.val.size.val ∧
  (d.ends false).val ≤ d.core.val.addr.val ∧ d.core.val.addr.val ≤ (d.ends true).val

def StrictStage : Prop :=
  Seeded → ∀ g (e : Round g) y, coreGuard (installed g).plan e.j.n e.x y →
    ∀ q ≤ e.stop, (e.j.data y q).kind = .germ → proper (e.j.data y q)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
