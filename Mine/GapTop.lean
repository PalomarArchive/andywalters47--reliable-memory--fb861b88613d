module

public import Mine.GapSeam
public import Mine.Present

/-! UNCOMPILED (written 22 Dec 2026 without a build machine; nothing here has been checked by Lean).

The top statement of `Mine/Present` with `NearGaps` replaced by `NearBrimSeams`. `EndDuel` was already an
input there, so the count of inputs stays at six and one of them gets smaller. None of the six is proved. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
set_option autoImplicit false
open Stage.Chain
theorem actual_of_brim (work : BayCrowd) (duel : EndDuel) (tight : NearBrinkPulse) (reach : NearReachCore)
    (c : NearBrimSeams) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_present work duel tight reach (near_gaps_of duel c) d
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_brim
