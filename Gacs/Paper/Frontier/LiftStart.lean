module

public import Gacs.Paper.Uniform.LiveReaderLiteral
public import Gacs.Paper.Uniform.LiveBill
public import Gacs.Paper.Uniform.LiveWatch

/-! §19.13. Dates of the actual final germ color job. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start.LiftSlot
open Eleven Twelve Thirteen Gacs.Paper.Uniform Gacs.Paper.Uniform.Live
open Live.Recover
open scoped Classical
noncomputable section
variable {s : Level} {v : Visit} {z : ℕ} {i : Ten.Input View}


def label (v : Visit) (z : ℕ) : Need :=
  ⟨v.s,v.addr,z,.color,false,.color,whole Slot.util⟩

def cycle (v : Visit) := 120*v.s.Q+2*v.code
def finalCall (v : Visit) (d : ℕ) :=
  d/cycle v = v.s.next.P ∧ d%cycle v < v.code

theorem labelCall (d : ℕ) (atEnd : finalCall v d) :
    (v.lift d).pending = some (label v (d%cycle v)) := by
  have off : ¬d/cycle v < v.s.next.P := (atEnd.1.ge).not_gt
  have on : (d/cycle v == v.s.next.P && decide (d%cycle v < v.code)) = true :=
    Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr atEnd.1,decide_eq_true atEnd.2⟩
  unfold cycle at off on
  unfold Visit.lift
  simp only [ite_eq_right off,ite_eq_left on]
  rfl

def limit (v : Visit) := v.s.next.P * cycle v + v.code
def last (v : Visit) := v.s.process + (limit v - 1)

theorem posted (v : Visit) (paid : calendarFee v.setup ≤ v.s.plan.R) :
    v.s.process ≤ last v ∧ last v < v.s.growing ∧
    finalCall v (last v - v.s.process) := by
  have pos : 0 < v.code := Nat.mul_pos (by omega : 0 < v.setup+42) (by have := (stages v.s).1; omega)
  have fee := v.inTime paid
  have l : cycle v ≤ v.cycle true := by
    simp only [cycle,Visit.cycle,Visit.runSlice,ite_true]
    omega
  have fit : limit v ≤ v.total := by
    have left := Nat.mul_le_mul_left v.s.next.P l
    unfold limit Visit.total Visit.refreshCost Visit.passCost
    omega
  have full : 0 < limit v := by unfold limit;omega
  unfold last
  refine ⟨le_self_add,by omega,?_⟩
  have c : v.code - 1 < cycle v := by unfold cycle;omega
  have d : limit v - 1 = v.code - 1 + cycle v * v.s.next.P := by
    unfold limit;rw [Nat.mul_comm (cycle v)];omega
  rw [Nat.add_sub_cancel_left,d]
  unfold finalCall
  rw [Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt c),
      Nat.div_eq_of_lt c,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c]
  omega

theorem blankAfter {d : ℕ} (late : limit v ≤ d) : v.lift d = Live.blank := by
  have large : 0 < cycle v := by have := (stages v.s).1;unfold cycle;omega
  have div : v.s.next.P ≤ d/cycle v :=
    (Nat.le_div_iff_mul_le large).mpr (le_self_add.trans late)
  have off : ¬d/cycle v < v.s.next.P := div.not_gt
  have done : (d/cycle v == v.s.next.P && decide (d%cycle v < v.code)) = false := by
    by_cases e : d/cycle v = v.s.next.P
    · have sum := Nat.div_add_mod d (cycle v)
      rw [e,Nat.mul_comm] at sum
      unfold limit at late
      have big : ¬d%cycle v < v.code := by omega
      rw [decide_eq_false big,Bool.and_false]
    simp [e]
  unfold cycle at done off
  unfold Visit.lift
  simp only [ite_eq_right off,done,Bool.false_eq_true,ite_false]

end
end Gacs.Paper.Frontier.Start.LiftSlot
