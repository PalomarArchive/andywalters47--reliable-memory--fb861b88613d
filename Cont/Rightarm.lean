module

public import Cont.Rival
public import Cont.Clearing2

/-! **Arms beside a standing row.** The row o stands. Then every arm to the right in the body to the right of o, and every arm to
the left in the body to the left of o, starts at the end of o: its root is a claim of a row which overlaps o or is o
(`rooted_short`), and the overlapping rows are bare (`Clean.kept_out`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y : ℤ} {a N n : ℕ} {D : Bool}

/-- The time after which the bodies beside a standing row are clear of strange arms. -/
def clearN (j : Stage p d) : ℕ := 533*(j.s.Q*highN j.s)+highN j.s+Window.seekN j+shortlife j

/-- **Every arm which points away from the standing row, in the body beside it, belongs to it.** -/
theorem arm_of_row (sites : ∀ i : ℤ, |i| ≤ j.s.Q → Site j (pt j y i) a N)
    (clean : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → Clean j z a N)
    (wide : 160000000000000000 ≤ j.s.Q) (st : ∀ i, i ≤ N → upright j o (date a i))
    (y0 : o+sign D*((j.s.Q:ℤ)*j.s.B) ≤ y) (y1 : y < o+sign D*((j.s.Q:ℤ)*j.s.B)+(j.s.Q:ℤ)*j.s.B)
    (late : clearN j ≤ n) (nN : n ≤ N) (fit : clearN j+warmup j ≤ N) (w : wing j y D (date a n)) :
    ∃ i : ℤ, 0 ≤ i ∧ i < j.s.Q ∧ y = pt j (o+sign D*((j.s.Q:ℤ)*j.s.B)) i ∧
      ((j.data y (date a n)).repair.addr.val:ℤ) = i+sign D*j.s.Q := by
  unfold clearN at late fit
  obtain ⟨m,m1,mQ,e,i,lo,hi,c⟩ := rooted_short sites (by omega) nN w
  have b : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have m1' : (1:ℤ)*j.s.B ≤ (m:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) b.le
  have mQ' : (m:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast mQ) b.le
  have key : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → ∀ k, claim j z k (date a i) → z = o := by
    intro z z0 z1 k c
    by_contra ne
    exact (clean z z0 z1).kept_out wide ne z0 z1 st (by omega) i (by omega) (by omega) k c
  cases D
  · have s0 : sign false = -1 := rfl
    rw [s0] at y0 y1 ⊢
    have base : rootBase j y false m = y+(m:ℤ)*j.s.B := by
      unfold rootBase back pt endAddr sign
      simp only [Bool.false_eq_true,ite_false]
      ring
    rw [base] at c
    have eq := key _ (by linarith) (by linarith) _ c
    refine ⟨(j.s.Q:ℤ)-m,by omega,by omega,by unfold pt; linarith,?_⟩
    unfold away at e
    simp only [Bool.false_eq_true,ite_false] at e
    omega
  · have s1 : sign true = 1 := rfl
    rw [s1] at y0 y1 ⊢
    have base : rootBase j y true m = y-(m:ℤ)*j.s.B-((j.s.Q:ℤ)-1)*j.s.B := by
      unfold rootBase back pt endAddr sign
      simp only [ite_true]
      ring
    rw [base] at c
    have eq := key _ (by linarith) (by linarith) _ c
    refine ⟨(m:ℤ)-1,by omega,by omega,by unfold pt; linarith,?_⟩
    unfold away at e
    simp only [ite_true] at e
    omega

/-- **No member of an overlapping row beside the standing row.** -/
theorem no_claim_beside (clean : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → Clean j z a N)
    (wide : 160000000000000000 ≤ j.s.Q) (st : ∀ i, i ≤ N → upright j o (date a i)) {z k : ℤ}
    (z0 : o-(j.s.Q:ℤ)*j.s.B < z) (z1 : z < o+(j.s.Q:ℤ)*j.s.B) (late : clearN j ≤ n) (nN : n ≤ N) (fit : clearN j+warmup j ≤ N)
    (c : claim j z k (date a n)) : z = o := by
  unfold clearN at late fit
  by_contra ne
  exact (clean z z0 z1).kept_out wide ne z0 z1 st (by omega) n (by omega) nN k c

end
end Gacs.Paper.SteadyBirth.Ext
