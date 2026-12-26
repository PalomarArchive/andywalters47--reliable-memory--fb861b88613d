module

public import Gacs.Paper.Frontier.GTargets
public import Gacs.Paper.Frontier.Trail

/-! Compile both interfaces without assuming a Frontier witness. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
noncomputable section

/-- §17.2. A proof of the residual positive task restores each actual
clock request. The installation covers the numerical hypotheses. -/
theorem toClock (proof : recovery) : recovered :=
  fun g j init q h => q.recover_scar (Stage.paid (Assembly.receiver.room g) j)
    (Stage.RecoveryWindow.discharge (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
    (proof g j q h))

end
end Gacs.Paper.Frontier.GTargets
