module

public import Gacs.Paper.Frontier.ContinuityPin
public import Gacs.Paper.S17.Relight.RepeatGoal

/-! §17.2. Outstanding physical recovery on the deployed receiver. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
noncomputable section

/-- Frontier.relight. A strike reaches this input only if a true
tip was struck or lost, fourteen distinct neighbouring unstruck
positions have recorded a loss, or a correctly addressed member
is lost after the clearance date. Prove the same full observation
on the original 60,000,000 deadline. Prior incident facts are
available for the surviving cases. Without a later loss, a mature
interior hit needs two actual early losses at one unstruck pitch. -/
abbrev census : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), Stage.Requested e →
      ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
        e.disrupted v a b → (e.nearEdge ∨ e.chargedLosses v a) →
        Stage.RecoveryWindow.Spread.exposure e v a →
        (e.Marginal v ∨ Stage.RecoveryWindow.Spread.twice e v a ∨
          Stage.RecoveryWindow.Spread.late e v) → e.lit v

end
end Gacs.Paper.Frontier.GTargets
