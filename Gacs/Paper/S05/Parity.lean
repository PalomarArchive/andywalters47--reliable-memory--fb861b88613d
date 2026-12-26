module

public import Gacs.Paper.S05.Errors
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring

/-! Gács Example 5.15, p. 48. Systematic encoding by
solving (5.12) on the final 2t symbols. We index the
equations starting at zero, so exponent j is j+1.
The proof works over any field containing the points. -/

@[expose] public section

namespace Gacs.Paper.RS
open Matrix
noncomputable section

variable {K : Type} [Field K] {N n t r : ℕ}

structure Points (K : Type) [Field K] (N : ℕ) where
  α : Fin N → K
  distinct : Function.Injective α
  nonzero : ∀ i, α i ≠ 0

def restrict (P : Points K N) (e : Fin r → Fin N) (inj : Function.Injective e) :
    Points K r := ⟨P.α ∘ e,P.distinct.comp inj,fun i => P.nonzero (e i)⟩

def moment (P : Points K N) (c : Block K N) (j : ℕ) : K :=
  ∑ i, c i * P.α i ^ (j+1)

def valid (P : Points K N) (t : ℕ) (c : Block K N) :=
  ∀ j < 2*t, moment P c j = 0

def powers (P : Points K N) := (vandermonde P.α)ᵀ * diagonal P.α

/-- The check matrix is a transposed Vandermonde with
each column multiplied by its evaluation point. -/
theorem powers_apply (P : Points K N) (j i : Fin N) :
    powers P j i = P.α i ^ (j.val+1) := by
  rw [powers,mul_diagonal,transpose_apply,vandermonde_apply,pow_succ]

/-- Its determinant is nonzero by distinctness and the
nonzero evaluation points. -/
theorem powers_unit (P : Points K N) : IsUnit (powers P).det := by
  rw [powers,det_mul,det_transpose,det_diagonal,isUnit_iff_ne_zero]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr P.distinct)
    (Finset.prod_ne_zero_iff.mpr fun i _ => P.nonzero i)

/-- Multiplication by the check matrix gives all moments
up through the number of points. -/
theorem powers_mul (P : Points K N) (c : Block K N) (j : Fin N) :
    (powers P *ᵥ c) j = moment P c j.val := by
  simp only [Matrix.mulVec,dotProduct,powers_apply,moment]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def solve (P : Points K N) (b : Block K N) := (powers P)⁻¹ *ᵥ b

/-- Solving the square system realizes every target moment
vector. This also applies when there are no errors. -/
theorem solve_correct (P : Points K N) (b : Block K N) (j : Fin N) :
    moment P (solve P b) j.val = b j := by
  rw [← powers_mul,solve,mulVec_mulVec,mul_nonsing_inv _ (powers_unit P),one_mulVec]

/-- The moments recover the original vector uniquely. -/
theorem solve_recovers (P : Points K N) (c : Block K N) :
    solve P (fun j => moment P c j.val) = c := by
  have h : (fun j : Fin N => moment P c j.val) = powers P *ᵥ c :=
    funext fun j => (powers_mul P c j).symm
  rw [h,solve,mulVec_mulVec,nonsing_inv_mul _ (powers_unit P),one_mulVec]

def parityPoints (P : Points K (n + 2*t)) :=
  restrict P (Fin.natAdd n) (Fin.natAdd_injective (2*t) n)

def inputPoints (P : Points K (n + 2*t)) :=
  restrict P (Fin.castAdd (2*t)) (Fin.castAdd_injective n (2*t))

def parity (P : Points K (n + 2*t)) (s : Block K n) :=
  solve (parityPoints P) (fun j => -moment (inputPoints P) s j.val)

def transmit (P : Points K (n + 2*t)) (s : Block K n) := Fin.append s (parity P s)

def takeInfo (t : ℕ) (w : Block K (n + 2*t)) : Block K n :=
  fun i => w (Fin.castAdd (2*t) i)

/-- The code is systematic. The first n symbols are
literally the message. -/
theorem systematic (P : Points K (n + 2*t)) (s : Block K n) :
    takeInfo t (transmit P s) = s :=
  funext (Fin.append_left _ _)

/-- The appended 2t check symbols enforce every equation
in (5.12). -/
theorem transmit_valid (P : Points K (n + 2*t)) (s : Block K n) :
    valid P t (transmit P s) := by
  intro j lt
  rw [moment,Fin.sum_univ_add]
  simp only [transmit,Fin.append_left,Fin.append_right]
  change moment (inputPoints P) s j + moment (parityPoints P) (parity P s) j = 0
  have e := solve_correct (parityPoints P)
    (fun i => -moment (inputPoints P) s i.val) ⟨j,lt⟩
  exact (congrArg (moment (inputPoints P) s j + ·) e).trans (add_neg_cancel _)

end
end Gacs.Paper.RS
