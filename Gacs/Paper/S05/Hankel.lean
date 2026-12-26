module

public import Gacs.Paper.S05.Locator

/-! Gács Example 5.15, (5.14), p. 49. Use the first
ν equations of the displayed system for the ν unknowns.
They use precisely syndromes of positive order ≤ 2ν.
This section proves the stated factorization and recovery. -/

@[expose] public section

namespace Gacs.Paper.RS
open Matrix
noncomputable section

variable {K : Type} [Field K] {r N t : ℕ}

def hankel (r : ℕ) (S : ℕ → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun j s => S (j.val+s.val)

def rhs (r : ℕ) (S : ℕ → K) : Block K r := fun j => -S (j.val+r)

def compute (r : ℕ) (S : ℕ → K) := (hankel r S)⁻¹ *ᵥ rhs r S

/-- The paper's A B Aᵀ decomposition, where A is the
transpose of Mathlib's Vandermonde and B has diagonal
entries Yᵣ Xᵣ. -/
theorem factor (P : Points K r) (Y : Block K r) :
    hankel r (moment P Y) =
      (vandermonde P.α)ᵀ * diagonal (fun i => Y i * P.α i) * vandermonde P.α := by
  apply Matrix.ext
  intro j s
  rw [Matrix.mul_apply]
  simp only [hankel,Matrix.of_apply,moment,mul_diagonal,transpose_apply,vandermonde_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add,pow_add]
  ring

/-- Nonzero errors at distinct nonzero points give a
nonsingular system of the true size. -/
theorem hankel_unit (P : Points K r) (Y : Block K r) (nz : ∀ i, Y i ≠ 0) :
    IsUnit (hankel r (moment P Y)).det := by
  rw [factor,det_mul,det_mul,det_transpose,det_diagonal,isUnit_iff_ne_zero]
  have h := det_vandermonde_ne_zero_iff.mpr P.distinct
  exact mul_ne_zero (mul_ne_zero h (Finset.prod_ne_zero_iff.mpr
    (fun i _ => mul_ne_zero (nz i) (P.nonzero i)))) h

/-- Solving (5.14) on the true error moments returns the
actual locator coefficient vector. -/
theorem computation (P : Points K r) (Y : Block K r) (nz : ∀ i, Y i ≠ 0) :
    compute r (moment P Y) = coefficients P := by
  have eq : rhs r (moment P Y) = hankel r (moment P Y) *ᵥ coefficients P :=
    funext fun j => (recurrence P Y j.val).symm
  rw [compute,eq,mulVec_mulVec,nonsing_inv_mul _ (hankel_unit P Y nz),one_mulVec]

/-- Only the available syndromes enter the square system
and its right side when the trial size is at most t. -/
theorem hankel_depends {S U : ℕ → K} (le : r ≤ t) (e : ∀ j < 2*t, S j = U j) :
    hankel r S = hankel r U ∧ rhs r S = rhs r U := by
  constructor
  · apply Matrix.ext
    intro i j
    exact e (i.val + j.val) (by omega)
  · funext i
    exact congrArg Neg.neg (e (i.val + r) (by omega))

variable [DecidableEq K] {P : Points K N} {y c : Block K N}

/-- At the actual count of corrupt symbols, the matrix
formed from the received word is invertible and the
computed coefficients find the actual error locations. -/
theorem locate (ok : valid P t c) (near : apart t y c) :
    IsUnit (hankel (differences y c).card (moment P y)).det ∧
      compute (differences y c).card (moment P y) =
        coefficients (selected P (differences y c)) := by
  obtain ⟨mat,vec⟩ := hankel_depends near (syndrome ok y)
  rw [compute,mat,vec]
  exact ⟨hankel_unit _ _ (errors_nonzero y c),computation _ _ (errors_nonzero y c)⟩

end
end Gacs.Paper.RS
