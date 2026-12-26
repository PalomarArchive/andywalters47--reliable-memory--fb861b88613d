module

public import Gacs.Paper.Frontier.ContinuityPin
public import Gacs.Paper.Frontier.SurvivalUse
public import Gacs.Paper.S17.Relight.ChargeUse

/-! §17.2 on the receiver with the original early-birth input. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

/-- Supply every previous service call, including both clock
branches, without a new hypothesis. -/
theorem survivalOfContinuity (work : continuity) : survival :=
  fun g j init e asked => Stage.RecoveryWindow.after_charge
    (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
    (work g j init e asked)

/-- Any old proof of service still works, including one that
chooses a different opening from the supplied one. -/
theorem continuityOfService (work : service) : continuity :=
  fun g j init e asked _ _ _ _ _ actual pending _ _ =>
    stageRecovery work g j init e asked actual pending

end
end Gacs.Paper.Frontier.GTargets
