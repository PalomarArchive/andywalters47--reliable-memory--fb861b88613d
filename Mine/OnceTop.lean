module

public import Mine.Five
public import Mine.EndOnce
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

/-! `NearBrinkPulse` with its last clause `EndFollow` (a fixed wait of 750 dwells of the end cell under a linked outer
cell) replaced by `EndOnce`: at some date between the end of the marks and the observation of the chosen slot the end
cell is not in its last 21 ticks. `NearBrinkOnce` is implied by `NearBrinkPulse` and gives relight's exact statement with
the other four inputs of `actual_of_five`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- `NearBrinkPulse` with `EndFollow` replaced by `EndOnce`. -/
def NearBrinkOnce : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      brink e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        e.EndPulse r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high) ∧
        j.EndOnce e.y r' (purged j.A (slot j v n)+3163*j.s.high) (j.observeAt (slot j v n) r')

/-- The first clauses of the input hold the slot. -/
theorem held_of_pulse {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (init : j.startBirth)
    {e : j.RecoveryWindow} {i : ℕ} {v a b : Time} {r r' : Rims j.s} {n : ℕ} (rem : e.Remaining i v a b r)
    (shape : e.Verge r') (idx : n < 1000) (still : e.Still r' a v n)
    (pulse : e.EndPulse r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high))
    (lost : ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high)) :
    1 ≤ r'.length ∧ e.NearHeld r' a (slot j v n) := by
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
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
  have heart := q.heart_of_pulse paid init large rem.hitSite shape.short shape.clear
    (by
      unfold Stage.RecoveryWindow.slot
      rw [add_assoc,add_assoc]
      exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _)
    stop still.outside pulse
  have close := q.near_of_heart paid init large rem.hitSite shape.short shape.clear
    (by
      unfold Stage.RecoveryWindow.slot
      rw [add_assoc,add_assoc]
      exact add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_self_add) _)
    stop still.outside heart
  have clear := q.near_end_clear_side paid init large shape.short some' shape.clear start stop still.outside close
  have clean := q.near_swept paid shape.short shape.clear start' stop still.outside clear
  exact ⟨some',still.verge_slot_late q paid init large shape idx clean lost⟩

/-- `NearBrinkOnce` asks no more than `NearBrinkPulse`. -/
theorem near_once_of_pulse (h : NearBrinkPulse) : NearBrinkOnce := by
  intro g j init e req i v a b r rem tip dark near
  obtain ⟨r',shape,n,idx,still,pulse,lost,bare⟩ := h g j init e req rem tip dark near
  obtain ⟨some',held⟩ := held_of_pulse init rem shape idx still pulse lost
  exact ⟨r',shape,n,idx,still,pulse,lost,held.end_once_of_follow rem.toUrgent
    (Stage.paid (Assembly.receiver.room g) j) shape.clear some' shape.short idx bare⟩

/-- `near_turned_of_arm` from `NearBrinkOnce`. -/
theorem near_turned_of_once (mid : NearStill) (tight : NearBrinkOnce) (reach : NearReachStill) : NearTurnedSlots := by
  intro g j init e req i v a b r rem tip dark
  by_cases near : brink e
  swap
  · exact near_turned_of_far mid reach g j init e req rem tip dark near
  obtain ⟨r',shape,n,idx,still,pulse,lost,once⟩ := tight g j init e req rem tip dark near
  obtain ⟨some',held⟩ := held_of_pulse init rem shape idx still pulse lost
  exact ⟨r',shape.clear,some',n,idx,held,fun _ _ => held.end_turned_of_once rem.toUrgent
    (Stage.paid (Assembly.receiver.room g) j) shape.clear some' shape.short idx once⟩

/-- Every strike near an end is lit, from `NearBrinkOnce` and the other four inputs of `actual_of_five`. -/
theorem near_tip_of_once (work : BaySnap) (tight : NearBrinkOnce) (reach : NearReachWorn)
    (brim : NearBrimSeams) (rest : NearEndRest) : NearTipL :=
  have gaps : NearGaps := near_gaps_of endDuel brim
  near_tip_of_turned
    (near_turned_of_once (near_still_of_local endDuel (local_of_firm (firm_of_crowd (crowd_of_snap work)))) tight
      (near_reach_of_over (near_over_of_core (near_core_of_short (near_short_of_worn reach)))))
    (near_seams_of (near_clocks_of_gaps gaps) (near_end_seams_of_rest_gaps gaps rest))

/-- relight's exact statement with `NearBrinkPulse` replaced by `NearBrinkOnce`. None of the five inputs is proved.
`NearBrinkPulse` is asked only of strikes near an end that are not lit, and those are lit by `near_tip_of_once`. -/
theorem actual_of_once (work : BaySnap) (tight : NearBrinkOnce) (reach : NearReachWorn)
    (brim : NearBrimSeams) (rest : NearEndRest) : actualOn ‹_› := by
  have three : NearTipL := near_tip_of_once work tight reach brim rest
  refine actual_of_five work ?_ reach brim rest
  intro g j init e req i v a b r rem tip dark _
  exact (dark (three g j init e req rem tip)).elim
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.held_of_pulse
#print axioms Gacs.Paper.Frontier.GTargets.near_once_of_pulse
#print axioms Gacs.Paper.Frontier.GTargets.near_turned_of_once
#print axioms Gacs.Paper.Frontier.GTargets.near_tip_of_once
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_once
