module

public import Cut22.Pin
public import Cut22.Lawful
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

/-! The localized window supplies the physical erasure needed by both consumers. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]

theorem missing_dates : MissingDates := by
  intro p d j z a n c large _ band win blank r late last i lo hi
  have row : StripOn j z a (clippedSpan j.s) n c := ⟨large,band,win,blank⟩
  exact row.cleared late last lo hi

theorem clip_clear : Frontier.Stage.RecoveryWindow.ClipClear :=
  continuous_clip missing_dates

end Gacs.Paper.Contested

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]

/-- Restore both the core of the long-flank route and the end pulse
when the hit stays away from both ends. -/
theorem clipped_to_tip : DirectRoute :=
  direct_to_tip Contested.clip_clear

end Gacs.Paper.Frontier.GTargets
