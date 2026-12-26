module

public import Gacs.Paper.Frontier.SurvivalPin
public import Gacs.Paper.Frontier.ServiceUse
public import Gacs.Paper.S17.Relight.SlowLink

/-! §17.2 on the receiver with the original early-birth input. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

/-- Supply every previous service call, including both clock
branches, without a new hypothesis. -/
theorem serviceOfSurvival (work : survival) : service :=
  fun g j init e asked => Stage.RecoveryWindow.after_disruption
    (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
    (work g j init e asked)

/-- Any old proof of service still works, including one that
chooses a different opening from the supplied one. -/
theorem survivalOfService (work : service) : survival :=
  fun g j init e asked _ _ _ _ _ actual pending _ =>
    stageRecovery work g j init e asked actual pending

end
end Gacs.Paper.Frontier.GTargets
