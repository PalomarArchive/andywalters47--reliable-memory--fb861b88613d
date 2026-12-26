module

public import Gacs.Paper.Uniform.LiveParityReserve

/-! §19.1. The encoder intervals are exactly the rechecks during Legalize. The result and Rand windows are disjoint from those intervals. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

theorem scheduled (paid : calendarFee v.setup ≤ v.s.plan.R) (h : Index)
    (a : n < v.code) :
    let c := clock v.s (first v h+n)
    v.compute c = v.comp false Slot.decoded (Slot.check h.2.val) n ∧
    perform v c = Systematic.transfer 36 (38+2*h.2.val) := by
  have z := (range v h)
  have w := space paid
  have q : 6*v.legalPeriod+5*v.code+6*v.s.Q ≤ Eval.unit v.s := (v.phase paid).1
  have l := (costs v).2.2.1
  have m : v.legalPeriod = 3*Systematic.span v + v.s.Q := rfl
  have r := Nat.mul_le_mul_right (Systematic.span v) h.2.isLt
  rw [Nat.succ_mul] at r
  let j := v.gap + v.code + n
  let i := j + Systematic.span v*h.2.val
  let t := i + v.legalPeriod*h.1.val
  have e : first v h+n = v.s.compute + (Eval.unit v.s + t) := by
    unfold t i j first; rw [Nat.mul_comm _ h.1.val,Nat.mul_comm _ h.2.val];omega
  have amt : Eval.unit v.s+t < 2*Eval.unit v.s ∧ t < 6*v.legalPeriod ∧
      v.s.compute+(Eval.unit v.s+t)<v.s.process := by
    unfold last ready at z; unfold ready at w
    omega
  have sm : Eval.unit v.s+t < v.s.compute/3 := by
    unfold Eval.unit Eval.span at *; omega
  have cost : j < Systematic.span v := by unfold Systematic.span j; omega
  have sub : i < v.legalPeriod := by unfold i; rw [Nat.mul_comm _ h.2.val]; omega
  have p : t%v.legalPeriod = i := by unfold t; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sub]
  have d : i/Systematic.span v = h.2.val := by
    unfold i; rw [Nat.add_mul_div_left _ _ l,Nat.div_eq_of_lt cost,zero_add]
  have x : i%Systematic.span v = j := by
    unfold i;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cost]
  have y : j - v.gap - v.code = n := by unfold j; omega
  have ge : ¬ j < v.gap := by unfold j; omega
  have ge' : ¬ j < v.gap + v.code := by unfold j; omega
  have lo : v.s.compute ≤ v.s.compute + (Eval.unit v.s+t) := by omega
  have nod : ¬ 3 ≤ h.2.val := by omega
  unfold Systematic.span at d x
  unfold Eval.unit Eval.span at *
  simp only [e,clock,Nat.add_sub_cancel_left,lo,amt.2.2,and_self,decide_true,
    Nat.div_eq_of_lt sm,Nat.mod_eq_of_lt sm,Visit.compute,perform,show ¬ 3 ≤ 0 by decide,
    decide_false,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,Nat.not_lt_of_ge
    (Nat.le_add_right _ _),amt.1,ite_true,Visit.prepare,beq_self_eq_true,amt.2.1,
    Bool.true_and,Visit.legalize,p,d,x,nod,ge,ge',y,show 0 < 3 by decide,
    Nat.le_add_right,Systematic.setup,Systematic.pre,Systematic.phase,Systematic.span]


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

