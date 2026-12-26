module

public import Gacs.Paper.Frontier.SurvivalPin
public import Gacs.Paper.S17.Relight.ChargeGoal

/-! §17.2. Outstanding physical recovery on the deployed receiver. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

/-- Frontier.relight. For an end strike or a strike interrupting all
service openings, give two ordinary dwells. Every long interior
attempt now carries a real charged loss on the exterior or an actual
loss inside after clearance. These are overlapping windows. -/
abbrev continuity : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), Stage.Requested e → e.relink

end
end Gacs.Paper.Frontier.GTargets
