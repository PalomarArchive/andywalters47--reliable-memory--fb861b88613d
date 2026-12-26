module

public import Mine.ShoreArm
public import Mine.Rest

/-! The present top statement: relight's exact statement from the six inputs that are still open. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
set_option autoImplicit false
open Stage.Chain
/-- relight itself, from the six inputs that are still open. None of the six is proved. -/
theorem actual_of_six : BayTied → EndDuel → NearBrinkArm → NearReachStill → NearGaps → NearEndSeams → actualOn ‹_› :=
  actual_of_shore
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_six
