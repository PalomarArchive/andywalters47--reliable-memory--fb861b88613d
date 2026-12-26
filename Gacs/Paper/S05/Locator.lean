module

public import Gacs.Paper.S05.Syndrome

/-! Gács Example 5.15, pp. 48–49. The formal unknowns
are ordered Λν, Λν₋₁, …, Λ₁. In this order the coefficient
matrix has the symmetric form on p. 49. Multiplying the
locator evaluated at the inverse point by x^ν realizes
the same root test using the reversed monic polynomial. -/

@[expose] public section

namespace Gacs.Paper.RS
open Polynomial
noncomputable section

variable {K : Type} [Field K] {r : ℕ} (P : Points K r)

def locator := ∏ i, (1 - X * C (P.α i) : K[X])
def monicLocator := ∏ i, (X - C (P.α i) : K[X])

def coefficients : Block K r := fun i => (monicLocator P).coeff i.val

def test (v : Block K r) (x : K) := (∑ i, v i * x^i.val) + x^r

/-- Multiplying the value of the paper's polynomial Λ at
1/x by x^ν gives the reversed monic polynomial at x. -/
theorem reciprocal (x : K) (nz : x ≠ 0) :
    x^r * eval x⁻¹ (locator P) = eval x (monicLocator P) := by
  simp only [locator,monicLocator,eval_prod,eval_sub,eval_one,eval_mul,eval_X,eval_C]
  rw [show x^r = ∏ _i : Fin r, x by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_sub,mul_one,← mul_assoc,mul_inv_cancel₀ nz,one_mul]

/-- The monic locator has degree equal to the number
of error points. -/
theorem locator_degree : (monicLocator P).natDegree = r := by
  rw [monicLocator,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (P.α i))]
  simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]

/-- The finite test evaluates exactly that polynomial.
Its leading coefficient is fixed at one. -/
theorem test_eval (x : K) : test (coefficients P) x = eval x (monicLocator P) := by
  have top := (monic_prod_X_sub_C P.α Finset.univ).coeff_natDegree
  change (monicLocator P).coeff (monicLocator P).natDegree = 1 at top
  rw [locator_degree] at top
  rw [eval_eq_sum_range,locator_degree,Finset.sum_range_succ,top,one_mul]
  exact congrArg (· + x^r)
    (Fin.sum_univ_eq_sum_range (fun i => (monicLocator P).coeff i * x^i) r)

/-- The trial test vanishes exactly at the error points. -/
theorem test_zero (x : K) : test (coefficients P) x = 0 ↔ ∃ i, x = P.α i := by
  simp only [test_eval,monicLocator,eval_prod,eval_sub,eval_X,eval_C,
    Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]

/-- The same statement for the original inverse-root
test with Λ as printed. -/
theorem inverse_zero (x : K) (nz : x ≠ 0) :
    eval x⁻¹ (locator P) = 0 ↔ ∃ i, x = P.α i := by
  rw [← test_zero,test_eval,← reciprocal P x nz,mul_eq_zero]
  exact (or_iff_right (pow_ne_zero r nz)).symm

/-- Equation (5.14) after reversing the order of the
unknown coefficients. The leading term has been moved
to the other side. -/
theorem recurrence (Y : Block K r) (j : ℕ) :
    (∑ s : Fin r, moment P Y (j+s.val) * coefficients P s) =
      -moment P Y (j+r) := by
  apply eq_neg_of_add_eq_zero_left
  unfold moment
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  have root := (test_zero P (P.α i)).mpr ⟨i,rfl⟩
  calc
    _ = Y i * P.α i^(j+1) * test (coefficients P) (P.α i) := by
      rw [test,mul_add,Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro s _
        rw [pow_add,pow_add,pow_add]
        ring
      · rw [pow_add,pow_add,pow_add]
        ring
    _ = 0 := by rw [root,mul_zero]

end
end Gacs.Paper.RS
