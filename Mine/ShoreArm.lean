module

public import Mine.NearEndArm
public import Mine.ShoreEnd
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

/-! The input for strikes wholly in the last 21 pitches, in the smaller shape of `NearEndArm`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- `NearEndArm` for strikes wholly in the last 21 pitches at an end, whether or not they touch the last three. -/
def NearBrinkArm : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      brink e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        e.EndNear r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        j.EndFollow e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

theorem near_turned_of_arm (mid : NearStill) (tight : NearBrinkArm) (reach : NearReachStill) : NearTurnedSlots := by
  intro g j init e req i v a b r rem tip dark
  by_cases near : brink e
  swap
  · exact near_turned_of_far mid reach g j init e req rem tip dark near
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  obtain ⟨r',shape,n,idx,still,close,lost,bare⟩ := tight g j init e req rem tip dark near
  have some' : 1 ≤ r'.length := by
    by_contra none
    have empty : r'.R ≤ r'.L := by unfold Rims.length at none; omega
    obtain ⟨m,on,hit⟩ := rem.hitSite
    exact shape.clear m on (by omega) hit
  have start : v+35632*j.s.high ≤ Stage.RecoveryWindow.slot j v n+3700*j.s.high := by
    unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc]
    refine add_le_add_right (le_trans ?_ le_self_add) _
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have stop : Stage.RecoveryWindow.slot j v (n+1)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have clear := q.near_end_clear_side paid init large shape.short some' shape.clear start stop still.outside close
  have clean := q.near_swept paid shape.short shape.clear
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start) stop still.outside clear
  have held := still.verge_slot_late q paid init large shape idx clean lost
  exact ⟨r',shape.clear,some',n,idx,held,fun _ _ => held.end_turned q paid shape.clear some' shape.short idx bare⟩

/-- relight from the inputs in their present shapes: `BayTied` and `EndDuel` for strikes 22 pitches or more from both
ends, `NearBrinkArm` and `NearReachStill` for the rest, and the two seam inputs near an end. -/
theorem actual_of_shore (work : BayTied) (duel : EndDuel) (tight : NearBrinkArm) (reach : NearReachStill)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_tied (tied_of_bay work) (near_tip_of_turned
    (near_turned_of_arm (near_still_of_bay duel work) tight reach) (near_seams_of (near_clocks_of_gaps c) d))
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_shore
