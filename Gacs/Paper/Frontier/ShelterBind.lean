module

public import Gacs.Paper.Frontier.ShelterBindGoal

/-! The exposure census is identical on both callers. Only the
type of permitted request changes. The ordinary case uses §17.2
directly, not a retrospective appeal to the period length. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
noncomputable section

theorem actual.clock (run : actual) : census :=
  fun g j init e _ => run g j init e trivial

theorem actual.closed (run : actual) (g : Goal)
    (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth)
    (q : j.Closed) : q.window.recovery := by
  let e := q.window
  have asked : need e := trivial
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
    · exact run g j init e asked incident pending disrupted losses paid edge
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


end
end Gacs.Paper.Frontier.GTargets
