module

public import Gacs.Paper.Frontier.ServicePin
public import Gacs.Paper.Frontier.GUse
public import Gacs.Paper.S17.Relight.SlotDischarge

/-! The same all-stage recovery pin, with its early input supplied
locally. The presentation pin is independent. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
noncomputable section

/-- The clock already receives early birth at the current stage
in the induction from below. There is no call to a future clock. -/
theorem stageRecovery (work : service) (g : Goal)
    (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.RecoveryWindow) (asked : Stage.Requested e) : e.outstanding :=
  Stage.RecoveryWindow.use_slots (Stage.paid (Assembly.receiver.room g) j)
    init (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
    (work g j init e asked)

/-- The two-dwell obligation consumed in both clock branches is
unchanged. -/
theorem fromService (work : service) : recovered :=
  fun g j init e asked => e.recover_scar (Stage.paid (Assembly.receiver.room g) j)
    (Stage.RecoveryWindow.discharge (Stage.paid (Assembly.receiver.room g) j) init
      (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
      (stageRecovery work g j init e asked))

/-- No extra recovery obligation has been introduced. The original
pinned result would suffice, even if some bands never get a grant. -/
theorem ofRecovery (proof : recovery) : service :=
  fun g j _ e asked _ _ _ _ _ actual pending _ => proof g j e asked actual pending

end
end Gacs.Paper.Frontier.GTargets
