module

public import Mine.TracesDepth
public import Mine.ShoreCore
public import Mine.ShorePulse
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

/-! The present top statement: relight's exact statement from the six inputs that are still open, in their smallest shapes. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
set_option autoImplicit false
open Stage.Chain
/-- relight itself. None of the six inputs is proved. -/
theorem actual_of_present (work : BayCrowd) (duel : EndDuel) (tight : NearBrinkPulse) (reach : NearReachCore)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_six_crowd work duel (near_arm_of_heart (near_heart_of_pulse tight)) (near_reach_of_over (near_over_of_core reach)) c d
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_present
