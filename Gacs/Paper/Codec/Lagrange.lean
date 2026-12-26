module

public import Gacs.Paper.S05.Parity

/-! Per-column §19.1 parity contributions. The fixed Vandermonde solve in Example 5.15 can be evaluated independently at each address then combined by XOR. -/

@[expose] public section

namespace Gacs.Paper.RS
open Matrix
noncomputable section
variable {K : Type} [Field K] {N n r t : ℕ}

/-- Any product of fewer than 2t linear factors gives a linear
combination of the printed parity equations. -/
theorem product_moment (P : Points K N) {c : Block K N} (ok : valid P t c)
    (b : Fin n → K) (e : Finset (Fin n)) (j : ℕ) (bound : j + e.card < 2*t) :
    ∑ i, c i * P.α i ^ (j+1) * ∏ l ∈ e, (P.α i-b l) = 0 := by
  induction e using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.prod_empty,mul_one]
    exact ok j (by simpa using bound)
  | @insert k e ne ih =>
    rw [Finset.card_insert_of_notMem ne] at bound
    have u := ih (j+1) (by omega)
    have v := ih j (by omega)
    refine Eq.trans ?_ (show _ = (0:K) from
      (congrArg₂ (· - ·) u (congrArg (b k * ·) v)).trans (by ring))
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.prod_insert ne,pow_succ _ (j+1)]
    ring

variable (P : Points K (n+2*t))

def pickCheck (j : Fin (2*t)) (x : K) :=
  x * ∏ k ∈ Finset.univ.erase j, (x - (parityPoints P).α k)

theorem check_self (j : Fin (2*t)) : pickCheck P j ((parityPoints P).α j) ≠ 0 := by
  apply mul_ne_zero ((parityPoints P).nonzero j)
  apply Finset.prod_ne_zero_iff.mpr
  exact fun k h => sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp h).1
    ((parityPoints P).distinct e.symm))

theorem check_other {j k : Fin (2*t)} (e : k ≠ j) :
    pickCheck P j ((parityPoints P).α k) = 0 := by
  rw [pickCheck,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e,Finset.mem_univ k⟩)
    (sub_self _),mul_zero]

/-- This is exactly the j-th parity symbol of transmit. No
inverse of the whole 2t-by-2t matrix needs to be run on tape. -/
theorem parity_column (a : Block K n) (j : Fin (2*t)) :
    parity P a j = -(∑ i, a i * pickCheck P j ((inputPoints P).α i)) *
      (pickCheck P j ((parityPoints P).α j))⁻¹ := by
  have u := product_moment P (transmit_valid P a) (parityPoints P).α (Finset.univ.erase j) 0
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin];have := j.isLt;omega)
  rw [Fin.sum_univ_add] at u
  simp only [transmit,Fin.append_left,Fin.append_right,Nat.zero_add,pow_one,mul_assoc] at u
  change (∑ i, a i * pickCheck P j ((inputPoints P).α i)) +
    (∑ i, parity P a i * pickCheck P j ((parityPoints P).α i)) = 0 at u
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ e => by
    rw [check_other P e, mul_zero])] at u
  rw [← eq_neg_of_add_eq_zero_right u,mul_inv_cancel_right₀ (check_self P j)]

end
end Gacs.Paper.RS
