module

public import Gacs.Paper.Time19.FromRepair

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

/-- Relax only the entry hypothesis of WorkBand's proof.
The live decoder, accepted packets and its capture tests stay fixed. -/
def OpenEnough : Prop :=
  ∀ g (j : Stage (installed g) g.val) (e : j.Task) h,
    Restored e h → Stretch j e.x (afterStorm e) h (j.s.Q/2)

end
end Gacs.Paper.Frontier.Time19
