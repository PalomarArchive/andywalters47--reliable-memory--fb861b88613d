module

public import Gacs.Paper.S12.Work

/-! The two quantitative guards needed by the outline
on p.117. Use the one-cell-short channel bound on p.115.
See #4062. -/

@[expose] public section

namespace Gacs.Paper.Twelve

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

/-- The retrieval period exceeds m complete transition
periods even at a 3/2 dwell ratio, if K≥2m. This compares
the stated stage lengths, without any stalls. -/
theorem retrieval_margin (s : Level) {m : ℕ} (h : 0 < m) (k : 2*m ≤ s.plan.K) :
    3*m*(s.U-s.growing) < 2*s.compute := by
  have d : 210 ≤ s.plan.R := Nat.le_of_dvd
    (lt_of_lt_of_le (by decide : 0 < 23) s.plan.large)
    ((dvd_mul_right _ _).trans s.plan.aligned)
  have p : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have q := (stages s).1
  have m1 : 39*m < 2 * (s.plan.K * s.plan.R * s.next.P) := by
    have := Nat.mul_le_mul k d
    have := Nat.le_mul_of_pos_right (s.plan.K * s.plan.R) p
    omega
  rw [show s.U-s.growing = 13*s.Q from by unfold Level.U Level.stop; omega]
  unfold Level.compute
  convert Nat.mul_lt_mul_of_pos_right m1 (show 0 < s.Q by omega) using 1 <;> ring

def addressed (x : ℕ → Head s) (n : ℕ) :=
  ∀ i, i+1 < n → (x (i+1)).addr.val = (x i).addr.val + 1

/-- Adjacent comparisons suffice for common raw
offset throughout a finite row. -/
theorem offset {x : ℕ → Head s} {n : ℕ} (a : addressed x n) {i : ℕ} (u : i < n) :
    (x i).addr.val = (x 0).addr.val + (i:ℤ) := by
  induction i with
  | zero => simp
  | succ i ih => rw [a _ u,ih (by omega)]; omega

/-- No length-Q interval with consecutive addresses
can be covered by legal channel cells. The directions
may be different. This excludes a pure channel in
Condition 12.6 without relying on the timing rules. -/
theorem no_channel_cover {x : ℕ → Head s} (a : addressed x s.Q)
    (l : ∀ i, i < s.Q → legal (x i)) :
    ¬∀ i, i < s.Q → ∃ j, (x i).kind = .channel j := by
  intro h
  have q := (stages s).1
  have bounds : ∀ i, i < s.Q →
      -(s.Q:ℤ)+1 ≤ (x i).addr.val ∧ (x i).addr.val ≤ 2*s.Q-2 ∧
      ((x i).addr.val < 0 ∨ (s.Q:ℤ) ≤ (x i).addr.val) := by
    intro i b
    obtain ⟨j,e⟩ := h i b
    specialize l i b
    cases j <;> simp only [legal,e,arm,Bool.false_eq_true,ite_false,ite_true] at l <;> omega
  obtain ⟨b,_,f⟩ := bounds 0 (by omega)
  rcases f with e|e
  · let i := (-(x 0).addr.val).toNat
    have z : (i:ℤ) = -(x 0).addr.val := Int.toNat_of_nonneg (by omega)
    have u : i < s.Q := by omega
    have := bounds i u
    have := offset a u
    omega
  · have u : s.Q-1 < s.Q := by omega
    have := bounds _ u
    have := offset a u
    omega

end
end Gacs.Paper.Twelve
