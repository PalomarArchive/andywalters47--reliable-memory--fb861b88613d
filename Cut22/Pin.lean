module

public import Cut22.ApartPulse
public import Cut22.CutBirth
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

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]

def DirectRoute : Prop := LateSnap → DirectBrink → ReachWithoutCore → FreshEnds → TipOrLate

theorem physical_to_tip (dates : Contested.MissingDates) : DirectRoute :=
  direct_to_tip (Contested.continuous_clip dates)

end Gacs.Paper.Frontier.GTargets
