module

public import Aperture22.Pin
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

/-! The short spatial cut holds for every pair of direct lower hits
in the actual guarded window. No additional physical premise. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Twenty
noncomputable section

theorem hit_twelve : HitTwelve := by
  intro p δ j e y z t u b c
  refine (Twenty.grouped_shift (s:=j.s) j.r j.h e.guarded b c ?_).1
  have h := Ten.in_I.mp b.1
  have k := Ten.in_I.mp c.1
  simp only [Bool.false_eq_true,ite_false] at h k
  rw [abs_lt]
  omega

theorem aperture_to_tip :
    LateSnap18 → Direct18 → ReachWithoutCore → FreshEnds → TipOrLate :=
  span_to_tip hit_twelve

end
end Gacs.Paper.Frontier.GTargets
