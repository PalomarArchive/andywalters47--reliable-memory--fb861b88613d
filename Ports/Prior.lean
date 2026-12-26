module

public import Ports.Before
public import Ports.Sending

/-! CLAUDE_1, 24 December 2026. §§19.2, 20.2. **A strike before the capture, in a colony with a linked earlier
capture.** The whole earlier period lies under a guard moved back over the isolation of the strike, so its vote gives a
codeword at the capture, off the common mask. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
variable {g : Goal} {j : MachineStage g} {o x y : ℤ} {a b f u z v₀ : Time} {scar : Fin 2 → ℕ}

/-- A guard around the receiver guards every colony at most two bodies away. -/
theorem side_guard (wide : Twenty.guarded j.r j.h x b true) (near : |o-x| ≤ 2*(j.s.next.B:ℤ)) :
    Twenty.guarded j.r j.h o b false := by
  rintro t act ⟨z,inz,bad⟩
  refine wide t act ⟨z,?_,bad⟩
  change z ∈ Ten.I j.s.next.B o false at inz
  change z ∈ Ten.I j.s.next.B x true
  rw [Ten.in_I] at inz ⊢
  rw [abs_le] at near
  simp only [Bool.false_eq_true,ite_false,ite_true] at inz ⊢
  omega

/-- No capture is early. -/
theorem capture_late (cap : captures j.r j.h o f) : 100000000000*j.s.high ≤ f := by
  have span : 100000000000*j.s.high ≤ Nineteen.settleSpan j.s := by
    unfold Nineteen.settleSpan Nineteen.settleDwells
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast le_min (by norm_num) (Curtain.wideQ j)
  by_contra! brief
  have row := (cap.patient 0 zero_le (by rw [zero_add]; exact brief.le.trans span)).1
  have q := row.2.2 0 (show 0 < j.s.Q from lt_of_lt_of_le (by decide) (stages j.s).1)
  have h : j.present (Nineteen.place j.s o 0) 0 := q.1
  have first := dormant_zero h
  have m : (j.data (Nineteen.place j.s o 0) 0).kind = .member := q.2
  exact Kind.noConfusion (first.1.symm.trans m)

/-- The window of a period between two captures. -/
def pastWindow (guard : Twenty.guarded j.r j.h o b false) (left : b+1000000000*halfRead j.s ≤ u+2*j.s.next.high)
    (right : f+3*j.s.high ≤ b+3*j.s.next.high) : j.RecoveryWindow where
  y := o
  a := b
  u := u
  v := f
  guarded := guard
  early t h := by
    have span := (repair_time j).2
    have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
    rify at left h span ⊢; linarith only [left,h,span,pos]
  past _ t h := by
    have span := (repair_time j).1
    rify at left h span ⊢; linarith only [left,h,span]
  stop := right
  after_start cap := no_dawn cap

/-- **The word at a capture after the strike is a codeword**, if an earlier capture is linked to it. -/
theorem prior_spelled {q : j.RecoveryWindow} (init : j.startBirth) (wide : Twenty.guarded j.r j.h x a true)
    (hit : hitAt j.s j.L j.h x a false y v₀) (near : |q.y-x| ≤ 2*(j.s.next.B:ℤ))
    (cov : Curtain.Broad j x v₀ scar q.y) (link : Any.Linked q u z)
    (after : v₀ ≤ q.u) (soon : q.u ≤ a+2*j.s.next.high) :
    ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) := by
  obtain ⟨one,half,nx⟩ := sizes j
  have act := hit.2.1.1
  have uf : u < q.u := link.step.trans link.next
  obtain ⟨b,hb⟩ : ∃ b, b+1000000000*halfRead j.s = min u v₀+2*j.s.next.high := by
    refine ⟨_,tsub_add_cancel_of_le ?_⟩
    refine le_trans ?_ le_add_self
    rify at one half nx ⊢; linarith only [one,half,nx]
  have mu : min u v₀ ≤ u := min_le_left _ _
  have mv : min u v₀ ≤ v₀ := min_le_right _ _
  have lag := link.lag
  rw [Nineteen.two_halves] at lag
  have uf' : q.u+3*j.s.high+1000000000*halfRead j.s ≤ min u v₀+5*j.s.next.high ∧
      v₀+1000000000*halfRead j.s < min u v₀+5*j.s.next.high := by
    rcases le_total u v₀ with h|h
    · rw [min_eq_left h]
      rify at after lag one half nx ⊢
      refine ⟨?_,?_⟩ <;> linarith only [after,lag,one,half,nx]
    rw [min_eq_right h]
    rify at soon act one half nx ⊢
    refine ⟨?_,?_⟩ <;> linarith only [soon,act,one,half,nx]
  obtain ⟨right',lo'⟩ := uf'
  have lo : v₀ < b+3*j.s.next.high := by
    rify at hb lo' ⊢; linarith only [hb,lo']
  have hi : b+3*j.s.next.high < v₀+5*j.s.next.high := by
    rify at hb mv one half ⊢; linarith only [hb,mv,one,half]
  have left : b+1000000000*halfRead j.s ≤ u+2*j.s.next.high := by
    rw [hb]; exact add_le_add_left mu _
  have right : q.u+3*j.s.high ≤ b+3*j.s.next.high := by
    rify at hb right' ⊢; linarith only [hb,right']
  have moved := Curtain.moved_guard wide hit lo hi
  let p := pastWindow (side_guard moved near) left right
  have H : Between j q.y b q.u u q.u := {
    band := by
      refine j.arm_visible moved near ?_ right
      have back : u ≤ leadIn j.s u+3*j.s.high := le_tsub_add
      rify at left back one half ⊢; linarith only [left,back,one,half]
    link := link.linked
    none := link.gap
    stop := le_rfl
    last := link.cap.1.2.2
    cost := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (capture_late link.prev) }
  obtain ⟨z,clean,held⟩ := struck_period (p:=p) (scar:=scar) init (cov.away H rfl rfl lo hi near) link.prev link.cap uf H
  exact ⟨z,clean,held.spells link.cap rfl rfl⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.prior_spelled
