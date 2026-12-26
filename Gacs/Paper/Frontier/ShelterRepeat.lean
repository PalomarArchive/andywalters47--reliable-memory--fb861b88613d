module

public import Gacs.Paper.Frontier.ShelterPrior

/-! Two clean full-body runs between equal captures, conditional on
§17.2 recovery for their own guard. The high row is observed.
This proof never takes a second decoded switch as an input. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Stage Stage.Pending Gap15
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

theorem repeated : RepeatGoal := by
  intro D δ j e w v a b big d late s
  let q : j.RecoveryWindow := {
    y := e.y
    a := e.a
    u := a
    v := w
    guarded := by
      intro t time
      rintro ⟨z,near,bad⟩
      apply Twenty.wideWatch.clear j.r j.h e.watched (z:=z) _ time bad
      rw [Ten.in_I] at near
      simp only [Bool.false_eq_true,ite_false] at near
      unfold sweepBand
      omega
    early := fun t h => predecessor e d late s t
      (h.trans_le (add_le_add_right le_self_add _))
    past := fun _ t h => predecessor e d late s t
      (h.trans_le (add_le_add_right le_add_self _))
    stop := (add_le_add_left d.order _).trans e.watched.2.2.2.1
    after_start := fun _ => (mul_lt_mul_of_pos_right (by norm_num : (2:Time)<3)
      (j.M.P.pos.trans_le j.M.P.ordered)).trans_le s.initial }
  refine ⟨q,rfl,rfl,rfl,rfl,across q big s.repeated.old.1.1 ?_⟩
  exact fun _ core _ =>
    ⟨b,⟨s.repeated.past.le,s.repeated.step.le⟩,core.late s.high s.repeated.late⟩

#print axioms repeated
#print axioms covered
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

