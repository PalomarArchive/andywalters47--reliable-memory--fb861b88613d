module

public import Cont.Kinds

/-! **What stands in the target body of a right sender** o: x = o-Q·B. As `kinds_right`, from the other side: each cell which covers a
part of the body of x is weaker than a growth cell to the left, or it is a cell of the left arm of o at its own pitch. The conditions
are that no overlapping row holds a claim, and that no growth cell to the right stands there. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y : ℤ} {a N n : ℕ} {t : Time}

/-- **The kinds in the target body.** -/
theorem kinds_left (sites : ∀ y, o-((j.s.Q:ℤ)+1)*j.s.B < y → y < o → ∀ i : ℤ, |i| ≤ j.s.Q → Site j (pt j y i) a N)
    (clean : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → Clean j z a N)
    (wide : 160000000000000000 ≤ j.s.Q) (st : ∀ i, i ≤ N → upright j o (date a i))
    (late : clearN j ≤ n) (nN : n ≤ N) (fit : clearN j+warmup j ≤ N)
    (empty : ∀ z, o-2*((j.s.Q:ℤ)*j.s.B) < z → z ≤ o-(j.s.Q:ℤ)*j.s.B → bare j z (date a n))
    (still : (j.data y (date a n)).kind ≠ .growth true)
    (y0 : o-((j.s.Q:ℤ)+1)*j.s.B < y) (y1 : y < o) :
    (j.data y (date a n)).kind.strength < (Kind.growth false).strength ∨
      ((j.data y (date a n)).kind = .growth false ∧ ∃ i : ℤ, 0 ≤ i ∧ i < j.s.Q ∧ y = pt j (o-(j.s.Q:ℤ)*j.s.B) i ∧
        ((j.data y (date a n)).repair.addr.val:ℤ) = i-j.s.Q) := by
  have b : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q2 := two_le j
  have e1 : ((j.s.Q:ℤ)+1)*j.s.B = (j.s.Q:ℤ)*j.s.B+j.s.B := by ring
  rw [e1] at y0
  rcases lt_or_ge (j.data y (date a n)).kind.strength (Kind.growth false).strength with h|h
  · exact .inl h
  by_cases mem : (j.data y (date a n)).kind = .member
  · obtain ⟨k,k0,kQ,c⟩ := member_claim mem
    have k0' : 0*(j.s.B:ℤ) ≤ k*j.s.B := mul_le_mul_of_nonneg_right k0 b.le
    have kQ' : k*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) b.le
    have e2 : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
    rw [e2] at kQ'
    exfalso
    rcases lt_or_ge (o-(j.s.Q:ℤ)*j.s.B) (y-k*(j.s.B:ℤ)) with q|q
    · unfold clearN at late fit
      exact (clean _ q (by linarith)).kept_out wide (by linarith : y-k*(j.s.B:ℤ) < o).ne q (by linarith) st (by omega) n (by omega) nN k c
    · exact empty _ (by linarith) q k c
  · have g : (j.data y (date a n)).kind = .growth false := by
      generalize (j.data y (date a n)).kind = K at h mem still ⊢
      revert h mem still
      revert K
      decide
    refine .inr ⟨g,?_⟩
    have inX : o-(j.s.Q:ℤ)*j.s.B ≤ y := by
      by_contra! low
      unfold clearN at late fit
      obtain ⟨m,m1,mQ,e,i,lo,hi,c⟩ := rooted_short (D := false) (sites y (by rw [e1]; exact y0) y1) (by omega) nN (.inr g)
      have m1' : (1:ℤ)*j.s.B ≤ (m:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) b.le
      have mQ' : (m:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast mQ) b.le
      have base : rootBase j y false m = y+(m:ℤ)*j.s.B := by
        unfold rootBase back pt endAddr sign
        simp only [Bool.false_eq_true,ite_false]
        ring
      rw [base] at c
      exact (clean (y+(m:ℤ)*j.s.B) (by linarith) (by linarith)).kept_out wide (by linarith : y+(m:ℤ)*j.s.B < o).ne (by linarith) (by linarith) st
        (by omega) i (by omega) (by omega) _ c
    have s0 : sign false = -1 := rfl
    have r := arm_of_row (D := false) (y := y) (sites y (by rw [e1]; exact y0) y1) clean wide st (by rw [s0]; linarith) (by rw [s0]; linarith)
      late nN fit (.inr g)
    rw [s0] at r
    obtain ⟨i,i0,iQ,yi,ad⟩ := r
    exact ⟨i,i0,iQ,by rw [yi]; congr 1; ring,by rw [ad]; ring⟩

end
end Gacs.Paper.SteadyBirth.Ext
