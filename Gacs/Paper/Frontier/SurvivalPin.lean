module

public import Gacs.Paper.Frontier.ServicePin
public import Gacs.Paper.S17.Relight.SlowPin

/-! §17.2. Outstanding physical recovery on the deployed receiver. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

/-- Frontier.relight. Prove the original two dwells for near-end
strikes or repeated disruption. In the latter case every allowable
interior band faces actual member loss or loss of exterior durability
with a failed lip test in every long attempt. Each short attempt
has a physical event as well. These costs may share witnesses. -/
abbrev survival : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), Stage.Requested e → e.settle

end
end Gacs.Paper.Frontier.GTargets
