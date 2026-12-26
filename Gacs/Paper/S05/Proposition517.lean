module

public import Gacs.Paper.S05.Complex

/-! Gács §5.4, Proposition 5.17, p. 50 and its use on
p. 109. The printed equality Qₖ Capₖ = Capₖ₊₁ does not
hold for general codes. For the aggregating case the same
counting argument can be normalized by payload length,
which really does obey that equality. Board #4004. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word)
noncomputable section

variable {q r Q h : ℕ} {φ : BlockCode (Word q) (Word r) Q}

def expendable (φ : BlockCode (Word q) (Word r) Q) (h : ℕ) :=
  h ≤ q ∧ ∃ keep : Fin (q-h) ↪ Fin q,
    Function.Injective (fun a i j => φ.encode a i (keep j))

/-- If deleting h bits per child still lets one recover
the parent, the Q reduced words must together have at
least the parent's bit capacity. -/
theorem retained_bits (ok : expendable φ h) : r ≤ Q * (q-h) := by
  obtain ⟨_,keep,inj⟩ := ok
  have cnt : Fintype.card (Word r) ≤ Fintype.card (Block (Word (q-h)) Q) :=
    Fintype.card_le_of_injective _ inj
  rw [capacity,Fintype.card_fun,capacity,Fintype.card_fin,← pow_mul,mul_comm] at cnt
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cnt

variable {cap : ℕ → ℕ} {H : Hierarchy (Letters cap)} {d : ℕ} {w : ℕ → ℕ}

def relative (cap w : ℕ → ℕ) (k : ℕ) := (w k : ℝ) / cap k

/-- The key telescoping step. Normalize total capacity
by the growing payload. Its decrease dominates each
dispensable relative width. -/
theorem redundancy_step (C : CodeComplex H d)
    (erase : ∀ k, expendable (H.φ k) (w k)) (k : ℕ) :
    relative cap w k ≤ relative (trackSize H d) cap k - relative (trackSize H d) cap (k+1) := by
  have sz : 0 < (trackSize H d k : ℝ) := by exact_mod_cast (C.F k).nonempty
  have inc : (trackSize H d k : ℝ) ≤ cap k := by exact_mod_cast fits (C.F k)
  have pos : (0:ℝ) < H.Q k := by exact_mod_cast arity_pos H k
  have sub : (cap (k+1) : ℝ) ≤ H.Q k * ((cap k : ℝ) - w k) := by
    rw [← Nat.cast_sub (erase k).1,← Nat.cast_mul]
    exact_mod_cast retained_bits (erase k)
  have dec := div_le_div_of_nonneg_right sub (mul_pos pos sz).le
  rw [mul_div_mul_left _ _ pos.ne',sub_div] at dec
  unfold relative
  rw [trackSize,Nat.cast_mul]
  have lower := div_le_div_of_nonneg_left (show 0 ≤ (w k : ℝ) by positivity) sz inc
  linarith

/-- In a centrally aggregating hierarchy the dispensable
fractions are summable with total at most the initial
ratio of capacity to payload, less one. -/
theorem redundancy_total (C : CodeComplex H d)
    (erase : ∀ k, expendable (H.φ k) (w k)) :
    Summable (relative cap w) ∧ (∑' k, relative cap w k) ≤ (cap 0 : ℝ) / d - 1 := by
  have nonneg (k) : 0 ≤ relative cap w k := by unfold relative; positivity
  have bound (n) : ∑ i ∈ Finset.range n, relative cap w i ≤ (cap 0 : ℝ) / d - 1 := by
    refine (Finset.sum_le_sum (s := Finset.range n) fun i _ => redundancy_step C erase i).trans ?_
    rw [Finset.sum_range_sub']
    apply sub_le_sub (le_refl _)
    exact (one_le_div (by exact_mod_cast (C.F n).nonempty :
      (0:ℝ) < trackSize H d n)).mpr (by exact_mod_cast fits (C.F n))
  exact ⟨summable_of_sum_range_le nonneg bound,Real.tsum_le_of_sum_range_le nonneg bound⟩

/-- The bound printed in 5.17 follows, in particular, when
the bottom payload occupies over half of its local state. -/
theorem redundancy_small (C : CodeComplex H d)
    (erase : ∀ k, expendable (H.φ k) (w k)) (large : cap 0 < 2*d) :
    (∑' k, relative cap w k) < 1 := by
  have dp : 0 < d := (C.F 0).nonempty
  have ratio : (cap 0 : ℝ) / d < 2 := (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast large)
  exact (redundancy_total C erase).2.trans_lt (by linarith)

end
end Gacs.Paper
