module

public import Gacs.Paper.S05.Correction

/-! §19.1 → decoding one old slot in parallel. Use the very same Hankel inverse as (5.14) to read the error magnitude at each root without collecting the list of other addresses. -/

@[expose] public section

namespace Gacs.Paper.RS
open Matrix
noncomputable section
variable {K : Type} [Field K] {N n r t : ℕ}

/-- v(x) H⁻¹ v(x)ᵀ, in increasing power order. -/
def weight (r : ℕ) (S : ℕ → K) (x : K) :=
  ∑ j : Fin r, (∑ i : Fin r, x^i.val * (hankel r S)⁻¹ i j) * x^j.val

def amplitude (r : ℕ) (S : ℕ → K) (x : K) := (x * weight r S x)⁻¹

/-- At a genuine nonzero error, this recovers Y itself. The
index is local. The moment vector is shared across the packet. -/
theorem amplitude_at (P : Points K r) (Y : Block K r) (nz : ∀ i, Y i ≠ 0) (i : Fin r) :
    amplitude r (moment P Y) (P.α i) = Y i := by
  let V := vandermonde P.α
  let D := diagonal (fun i => Y i * P.α i)
  let H := hankel r (moment P Y)
  have a : Vᵀ * D * V * H⁻¹ = 1 := by
    rw [← factor]
    exact mul_nonsing_inv _ (hankel_unit P Y nz)
  have b : D * (V * H⁻¹ * Vᵀ) = 1 := by
    have u : IsUnit Vᵀ.det := by
      rw [det_transpose, isUnit_iff_ne_zero]
      exact det_vandermonde_ne_zero_iff.mpr P.distinct
    calc
      _ = Vᵀ⁻¹ * (Vᵀ * (D * (V * H⁻¹ * Vᵀ))) := (nonsing_inv_mul_cancel_left _ _ u).symm
      _ = Vᵀ⁻¹ * ((Vᵀ * D * V * H⁻¹) * Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [a,Matrix.one_mul,nonsing_inv_mul _ u]
  have d := congrArg (fun M : Matrix (Fin r) (Fin r) K => M i i) b
  change (D * (V * H⁻¹ * Vᵀ)) i i = (1 : Matrix (Fin r) (Fin r) K) i i at d
  unfold D at d
  rw [diagonal_mul,one_apply_eq,mul_assoc] at d
  apply inv_eq_of_mul_eq_one_left
  simpa only [V,H,Matrix.mul_apply,transpose_apply,vandermonde_apply,weight] using d

variable [DecidableEq K] {P : Points K N} {y c : Block K N}

/-- Every coordinate consults only its own old symbol, its
own point, the trial order and the first 2r moments. -/
def localTrial (r : ℕ) (S : ℕ → K) (x a : K) :=
  if test (compute r S) x = 0 then a - amplitude r S x else a

theorem trial_at (ok : valid P t c) (near : apart t y c) (i : Fin N) :
    localTrial (differences y c).card (moment P y) (P.α i) (y i) = c i := by
  let E := differences y c
  have hit : test (compute E.card (moment P y)) (P.α i) = 0 ↔ i ∈ E := by
    have eq := congrArg (fun R : Finset (Fin N) => i ∈ R) (positions_exact ok near)
    simpa only [positions,Finset.mem_filter,Finset.mem_univ,true_and,eq_iff_iff] using eq
  change localTrial E.card _ _ _ = _
  unfold localTrial
  split
  next h =>
    let a := (index E).symm ⟨i, hit.mp h⟩
    have ix : (index E a).val = i := by simp [a]
    have x : (selected P E).α a = P.α i := by
      change P.α (index E a).val = _
      rw [ix]
    have eq := amplitude_at (selected P E) _ (errors_nonzero y c) a
    rw [x] at eq
    have he : hankel E.card (moment P y) =
        hankel E.card (moment (selected P E) (takeAt E (y-c))) :=
      (hankel_depends near (syndrome ok y)).1
    unfold amplitude weight at eq ⊢
    rw [he,eq]
    change y i - (y (index E a).val - c (index E a).val) = _
    rw [ix, sub_sub_cancel]
  next h =>
    exact of_not_not fun e => h (hit.mpr ((differs_iff _).mpr e))

end
end Gacs.Paper.RS
