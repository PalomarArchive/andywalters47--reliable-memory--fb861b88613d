module

public import Mine.EndDuelProof
public import Mine.GapTop
public import Mine.SeamsInput
public import Mine.EndFill
public import Mine.ChainInput
public import Mine.EndRoots
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! relight's exact statement from five open inputs. `EndDuel` is proved (`Mine/EndDuelProof`, the lab's proof), `NearGaps`
and `NearEndSeams` are cut down to `NearBrimSeams` and `NearEndRest`, `NearReachCore` to `NearReachWorn`, and `BayCrowd` to `BaySnap`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
set_option autoImplicit false
open Stage.Chain
/-- relight itself. None of the five inputs is proved. -/
theorem actual_of_five (work : BaySnap) (tight : NearBrinkPulse) (reach : NearReachWorn)
    (brim : NearBrimSeams) (rest : NearEndRest) : actualOn ‹_› :=
  have gaps : NearGaps := near_gaps_of endDuel brim
  actual_of_present (crowd_of_snap work) endDuel tight (near_core_of_short (near_short_of_worn reach)) gaps (near_end_seams_of_rest_gaps gaps rest)
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_five
