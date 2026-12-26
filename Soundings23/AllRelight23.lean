module

public import Bind22.Result
public import Gacs.Paper.Frontier.ShelterBind

@[expose] public section

/- The #6332 test replayed the relight chain with the condition `need` dropped. In the joint tree `GTargets.actual` already
covers every window, so the statement for all windows follows from `GTargets.relight_bound` itself and the second copy of the
chain is gone. -/
namespace Gacs.Paper.Frontier.GTargets.Any23
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 3900000
set_option exponentiation.threshold 6000
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal

theorem every_of (run : GTargets.actual) (g : Goal)
    (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (e : j.RecoveryWindow) : e.recovery := by
  have paid := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  apply e.recover_scar paid
  apply Stage.RecoveryWindow.discharge paid init big
  apply Stage.RecoveryWindow.use_slots paid init big
  apply Stage.RecoveryWindow.after_disruption paid init big
  apply Stage.RecoveryWindow.after_charge paid init big
  intro i v a b r incident pending disrupted losses
  by_cases paid : Stage.RecoveryWindow.Spread.exposure e v a
  · by_cases edge : e.Marginal v ∨ Stage.RecoveryWindow.Spread.twice e v a ∨
        Stage.RecoveryWindow.Spread.late e v
    · exact run g j init e trivial incident pending disrupted losses paid edge
    obtain ⟨r₀,base⟩ := Stage.RecoveryWindow.fitRims v incident.hitSite (fun h => edge (.inl h))
    exact Stage.RecoveryWindow.Spread.repeatBound incident.toUrgent
      (Stage.paid (Assembly.receiver.room g) j) init
      (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
      (incident.toUrgent.positioned base) (fun h => edge (.inr (.inl h)))
      (fun h => edge (.inr (.inr h)))
  exact Stage.RecoveryWindow.Spread.census incident.toUrgent
    (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
    incident.hitSite paid

/-- No hypothesis beyond the stage's own start. -/
theorem every_window (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
    (init : j.startBirth) (e : j.RecoveryWindow) : e.recovery :=
  every_of GTargets.relight_bound g j init e

end
end Gacs.Paper.Frontier.GTargets.Any23
