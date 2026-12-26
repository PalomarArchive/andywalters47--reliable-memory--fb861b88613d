module

public import Gacs.Paper.Frontier.GTargets
public import Gacs.Paper.S17.Relight.SlotRequest

/-! Pin for the remaining physical recovery jobs. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
noncomputable section

/-- §17.2 → Frontier.relight. The local clock construction supplies
startBirth from below, never from a later use of this field. For each
remaining incident with an end hit or a physical cost across every
slot on every eligible interior band, provide the original two dwells.
An end hit still needs one-sided repair. An interior hit still needs
control of the two exposed faces, member losses, old links, spoiled
grants and unresolved seams. No successful slot is assumed. -/
abbrev service : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), Stage.Requested e → e.delayed

end
end Gacs.Paper.Frontier.GTargets
