module

public import Mine.OnceTop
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

/-! relight's exact statement from four open inputs. `NearBrimSeams` is now proved (`brim_joined`, the lab's proof), and
`NearBrinkPulse` is replaced by the weaker `NearBrinkOnce`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
set_option autoImplicit false
/-- relight itself. None of the four inputs is proved. -/
theorem actual_of_brim_done (work : BaySnap) (tight : NearBrinkOnce) (reach : NearReachWorn) (rest : NearEndRest) : actualOn ‹_› :=
  actual_of_once work tight reach brim_joined rest
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.brim_joined
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_brim_done
