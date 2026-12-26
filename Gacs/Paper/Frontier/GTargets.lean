module

public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.S17.RecoveryUse
public import Gacs.Paper.S17.Relight.ScarRoute
public import Gacs.Paper.Frontier.AttributionResolve

/-!
FRESH · 18 December 2026. Positive obligations for G on the joint receiver.
Attribution is used directly. ServicePin narrows the recovery work.
Frontier.recoveryPin still has the original recovery statement.
They have no Frontier argument. Each quantifies over every goal, stage
and applicable history. The last two propositions pin the consumers so
that changing a local strategy cannot quietly move the goal.
-/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
open SelfOrg Twenty
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

/-- §17.2 → Frontier.relight. At each requested window, restore all
ordinary members for two consecutive lower dwells between 20 and
60,000,000 upper bounds on a lower dwell after the hit. Remaining
supplies the strike, reserve, flanks and recurrence. PendingService
leaves the wide, early and end cases, or an interior loss of exterior
support, seam, survival, backing or a usable bid. Prove recovery in
those cases. No hypothesis of successful repair is an input. -/
abbrev recovery : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.RecoveryWindow),
    Stage.Requested e → e.outstanding

/-- §§15–16, 20.6 → Frontier.entry. Under the upper reliability and
the two guards in Stage.Attribution.entry, a bare point between facing
bodies must see an actual meeting, on time and with the required lead.
The two sightings need not have a common date. -/
abbrev entry : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), Stage.Attribution.entry j

/-- §§15–16, 20.6 → §21.8. On a reliable upper level, a color that lasts there
comes down to this level after `stay` upper periods. Proved in Play. -/
abbrev defense : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), Stage.Attribution.defense j

/-- Clock consumer. The receiver pays for size and timing. The early
birth input is still shared with the startup proof. -/
def recovered : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val),
    j.startBirth → j.restoredOnDemand

end
end Gacs.Paper.Frontier.GTargets
