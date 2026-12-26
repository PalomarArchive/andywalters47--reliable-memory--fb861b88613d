module

public import Middle22.Outside
public import Middle22.InnerLit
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

/-! A real late loss away from both ends needs no additional input.
The same bounds also discharge the middle case for a general Remaining. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Stage Stage.RecoveryWindow
noncomputable section
set_option autoImplicit false

/-- The actual strike width rules out the wide exception to the bay argument. -/
theorem middle_still : BayStill :=
  bay_still_of_rule lends_of_rule bay_stands
    (fun _ _ _ e _ _ _ _ _ _ _ _ big => (narrow_of_twelve hit_twelve e big).elim)

theorem middle_lit (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
    (init : j.startBirth) (e : j.RecoveryWindow) (req : need e)
    {i v a b r} (rem : e.Remaining i v a b r) (inside : ¬nearEnds e) : e.lit v := by
  by_contra dark
  obtain ⟨r',shape,n,one,top,still⟩ := middle_still g j init e req rem inside dark
  exact dark (inner_lit g j init e req rem shape.bay shape.gap shape.first shape.last one (by omega) still)

theorem interior_late : InteriorLate := by
  intro g j init e req i v a b r rem _ _ _ _ inside
  exact middle_lit g j init e req rem inside

theorem end_to_late (rest : EndLate) : LateOnly := split_late rest interior_late

theorem relightFromEnds (rest : EndLate) : actualOn ‹_› :=
  relightFromLate (end_to_late rest)

end
end Gacs.Paper.Frontier.GTargets
