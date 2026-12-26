module

public import Cont.Bidrow
public import Cont.Gonesoon

/-! **On dry ground every untouched base near a sender is bare soon after the start of the window.** The last conversion before that has a
word, by the rows beside it, and a germ is excluded by the row of the sender. The candidate rules enter as `lateSafe` (R5), `ordered` (R4)
and `openLoose` (the looser starting age). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- **Rule R4**, as it is used: the cells of an arm finish from the far end. -/
def ordered {p : Design} {d : ℝ} (j : Stage p d) : Prop := ∀ z a N D, Order j z a N D

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {A lo : Time} {a N h r r₀ T : ℕ}

theorem wordAt.unshift (w : wordAt g j z (a+r) h) : wordAt g j z a (r+h) := by
  obtain ⟨c,c1,c2,cap,on⟩ := w
  rw [date_shift] at c1 c2
  exact ⟨c,c1,by rwa [Nat.add_assoc],cap,on⟩

/-- What the word of a conversion needs, on dry ground. -/
theorem Dryzone.flanked (D : Dryzone j x a N lo) (R4 : ordered j) (R5 : lateSafe j) (rN : r₀ ≤ N)
    (back : lo+2*j.s.high+attribSpan j.s+400*j.s.high ≤ date a r₀)
    (l : x-(j.s.next.B:ℤ) ≤ z+j.s.B) (u : z ≤ x+(j.s.next.B:ℤ)+j.s.B) :
    Flanked g j z (a+r₀) (N-r₀) lo (lo+2*j.s.high) := by
  have B := wide_body j
  have D' : Dryzone j x (a+r₀) (N-r₀) lo := D.part (by omega)
  have H0 : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have side : ∀ E, x-2*(j.s.next.B:ℤ) ≤ besideRow j z E+j.s.B ∧ besideRow j z E ≤ x+2*(j.s.next.B:ℤ)+j.s.B := by
    intro E
    unfold besideRow pt
    cases E <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith [B.2.2,B.1]
  refine ⟨fun E => D'.clean (by linarith [(side E).1,B.1]) (by linarith [(side E).2,B.1]),fun E => D'.arms (side E).1 (side E).2,
    fun E => D'.rim (side E).1 (side E).2,?_,?_,?_,le_add_self,fun E => R4 _ _ _ _,fun z' _ near => ?_,fun _ _ _ _ => tame_right R5⟩
  · refine lt_of_lt_of_le ?_ D'.start
    gcongr
    exact lt_mul_of_one_lt_left H0 (by norm_num)
  · have h := D'.row (z := z) (by linarith [B.1]) (by linarith [B.1])
    exact fun y hy t t1 t2 => h y hy t (le_self_add.trans_lt t1) t2
  · rw [date_shift,Nat.add_zero]; exact back
  · have h := abs_lt.mp near
    rw [← B.2.2] at h
    exact D'.clean (by linarith [h.1,B.1]) (by linarith [h.2,B.1])

/-- The dates from the start of the window to the end of the last conversion which needs no attention. -/
def clearedN (j : Stage (Assembly.receiver.design g) g.val) (r₀ : ℕ) : ℕ := r₀+convN j+swiftN j+3000*(j.s.Q*highN j.s)+1

end
end Gacs.Paper.SteadyBirth
