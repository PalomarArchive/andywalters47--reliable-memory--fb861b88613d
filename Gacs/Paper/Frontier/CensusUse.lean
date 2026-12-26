module

public import Gacs.Paper.Frontier.CensusPin
public import Gacs.Paper.Frontier.ContinuityUse
public import Gacs.Paper.S17.Relight.RepeatUse

/-! §17.2. The local count supplies recovery on the same installation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
noncomputable section

/-- Every uncharged history is supplied by the proved spacing and
retention argument. On a charged history use exactly its open case. -/
theorem continuityOfCensus (work : census) : continuity := by
  intro g j init e asked i v a b r incident pending disrupted losses
  by_cases paid : Stage.RecoveryWindow.Spread.exposure e v a
  · by_cases edge : e.Marginal v ∨ Stage.RecoveryWindow.Spread.twice e v a ∨
        Stage.RecoveryWindow.Spread.late e v
    · exact work g j init e asked incident pending disrupted losses paid edge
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

/-- Package the input used by both clock consumers. -/
theorem serviceOfCensus (work : census) : service :=
  serviceOfSurvival (survivalOfContinuity (continuityOfCensus work))

/-- The original formulation continues to suffice. -/
theorem censusOfService (work : service) : census :=
  fun g j init e asked _ _ _ _ _ actual pending _ _ _ _ =>
    stageRecovery work g j init e asked actual pending

end
end Gacs.Paper.Frontier.GTargets
