module

public import Mine.NearEndBare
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

/-! The input for openings at an end of the row with `EndTurned` replaced by the question about our own arm. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow
open scoped Classical ENNReal
noncomputable section

/-- What is left at an opening that reaches an end or nearly so: a still window; no near-side covering colony at it; no
late loss of a right neighbour's offer; and an arm
of our own colony on a struck end cell that keeps up with it in the last 21 ticks. -/
def NearEndArm : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offRim e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        e.EndNear r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        j.EndFollow e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

theorem near_end_side_of_arm (h : NearEndArm) : NearEndSide := by
  intro g j init e req i v a b r rem tip dark off
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  obtain ⟨r',shape,n,idx,still,near,lost,bare⟩ := h g j init e req rem tip dark off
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
  have start' : v+5654*j.s.high ≤ Stage.RecoveryWindow.slot j v n+3700*j.s.high :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans start
  have stop : Stage.RecoveryWindow.slot j v (n+1)+3700*j.s.high ≤ v+60000000*j.s.high := by
    refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
    unfold Stage.RecoveryWindow.slot
    rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have clear := q.near_end_clear_side paid init large shape.short some' shape.clear start stop still.outside near
  have clean := q.near_swept paid shape.short shape.clear start' stop still.outside clear
  have held := still.verge_slot_late q paid init large shape idx clean lost
  exact ⟨r',shape,n,idx,still,near,lost,fun _ =>
    held.end_turned q paid shape.clear some' shape.short idx bare⟩

theorem actual_of_end_arm (one : LateL) (two : LongClocks) (a : NearLate) (b : NearBandLate)
    (b' : NearEndArm) (c : NearGaps) (d : NearEndSeams) (four : WideStrike) : actualOn ‹_› :=
  actual_of_end_side one two a b (near_end_side_of_arm b') c d four
end
end Gacs.Paper.Frontier.GTargets
