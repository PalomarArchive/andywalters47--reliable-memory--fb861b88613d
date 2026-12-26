module

public import Short22.Receipt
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

/-! The end case of width at most 21 does not depend on how late the
loss was, or on its overlap with a clip. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Stage Stage.RecoveryWindow
noncomputable section
set_option autoImplicit false

theorem short_late : ShortLate := by
  intro g j init e _ i v a b r rem _ _ _ _ _ edge
  have tip : nearTipL e := by
    obtain ⟨k,on,hit⟩ := rem.hitSite
    refine ⟨k,on,hit,?_⟩
    rcases edge with low|high
    · exact .inl ((low k on hit).trans (by decide))
    have := high k on hit
    omega
  exact short_paid short_receipt init rem tip edge

theorem wide_to_end (rest : WideLate) : EndLate := split_end_late rest short_late

theorem relightFromWide (rest : WideLate) : actualOn ‹_› :=
  relightFromEnds (wide_to_end rest)

end
end Gacs.Paper.Frontier.GTargets
