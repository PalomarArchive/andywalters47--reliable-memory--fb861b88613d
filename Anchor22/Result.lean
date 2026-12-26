module

public import Door22.Result
public import Anchor22.Pin
public import Anchor22.SmallLate
public import Anchor22.Recover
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

/-! The no-late case from the authentic caller. Retain the active
window, its paid landing and the same effective input throughout. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

theorem clipped_without_late : ClippedWithoutLate := by
  intro g j init e _ i v a b r rem clipped bill
  have q := rem.toUrgent
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  by_cases off : offEnds e
  · obtain ⟨r',shape⟩ := locate_inlet rem.hitSite off
    exact (inlet_unclipped shape (inlet_planted q f init big shape) clipped).elim
  by_cases near : brink e
  · have tip : nearTipL e := by
      obtain ⟨k,on,hit⟩ := rem.hitSite
      refine ⟨k,on,hit,?_⟩
      rcases near with low|high
      · exact .inl ((low k on hit).trans (by decide))
      have := high k on hit
      omega
    obtain ⟨r',shape,edge,pulse⟩ := brink_five init q tip near
    exact short_lit_of_no_late init rem shape.shape edge pulse (j.no_rim _ _ _) bill
  obtain ⟨r',shape⟩ := locate_reach rem.hitSite off
  have clear := shape.clear
  have edge := shape.edge
  have deep : 22 ≤ r'.length ∧ e.Apart true ∧ e.Apart false := by
    unfold brink at near
    push Not at near
    obtain ⟨⟨k,on,hit,far⟩,l,on',hit',far'⟩ := near
    have low : ¬(k < r'.L ∨ r'.R ≤ k) := fun h => clear k on h hit
    have low' : ¬(l < r'.L ∨ r'.R ≤ l) := fun h => clear l on' h hit'
    refine ⟨?_,apart_left far hit,apart_right (by omega) hit'⟩
    unfold Rims.length
    rcases edge with g|g <;> omega
  exact q.held_lit f init big bill clear edge deep.1 (shape.snug q.core.size) deep.2.1 deep.2.2

/-- All obligations on clipped histories now require a genuine later
loss. The original implication is still available to all consumers. -/
theorem late_to_tip (rest : LateOnly) : TipOrLate :=
  split_tip rest clipped_without_late

theorem relightFromLate (rest : LateOnly) : actualOn ‹_› :=
  relightFromTips (late_to_tip rest)

end
end Gacs.Paper.Frontier.GTargets
