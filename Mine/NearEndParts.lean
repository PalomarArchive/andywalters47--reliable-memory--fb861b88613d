module

public import Mine.NearHostHeld

/-! `NearRimStill` with its foreign part reduced to `EndClear`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Stage Stage.RecoveryWindow Fifteen
open scoped Classical ENNReal
noncomputable section

/-- Strikes on the last three pitches. One still window in which no member near the opening belongs to a colony
covering our struck end pitch, no disjoint right neighbour withdraws an offer, and the lips are over age 48. -/
def NearEndStill : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offRim e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        j.EndClear e.y r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLost e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        (r'.L = 0 ∨ r'.R = j.s.Q → ∀ m, lip (j:=j) r' m →
          48 < (Seventeen.row j.A e.y (j.observeAt (slot j v n) r') m).age.on)

theorem near_rim_still_of (h : NearEndStill) : NearRimStill := by
  intro g j init e req i v a b r rem tip dark off
  obtain ⟨r',shape,n,idx,still,clear,lost,old⟩ := h g j init e req rem tip dark off
  refine ⟨r',shape,n,idx,still,rem.toUrgent.near_swept (Stage.paid (Assembly.receiver.room g) j)
    shape.short shape.clear ?_ ?_ still.outside clear,lost,old⟩
  · unfold Stage.RecoveryWindow.slot
    rw [add_assoc,add_assoc]
    refine add_le_add_right (le_trans ?_ le_self_add) _
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
  unfold Stage.RecoveryWindow.slot
  rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- relight's exact statement from the inputs that are left. -/
theorem actual_of_end_parts (one : LateL) (two : LongClocks) (a : NearLate) (b : NearBandLate)
    (b' : NearEndStill) (c : NearGaps) (d : NearEndSeams) (four : WideStrike) : actualOn ‹_› :=
  actual_of_edge_parts one two a b (near_rim_still_of b') c d four
end
end Gacs.Paper.Frontier.GTargets
