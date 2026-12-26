module

public import Gacs.Paper.S14.Freeze

/-! Literal propagation in 14.17 without any
part (1) calls. Start with just Δ−1 at the origin.
The center clear timer need only be off its last
tick at the first update. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

def lit (n : ℕ) (i : ℤ) :=
  -1 ≤ i ∧ -(n:ℤ) ≤ i ∧ i ≤ n ∧ i+1 < reach

def ramp (n : ℕ) (i : ℤ) : Pin :=
  ⟨if lit n i then (reach:ℤ)-1-i else 0,by
    rw [Set.mem_Icc]; unfold lit; split_ifs <;> omega⟩

/-- At time zero just a single damaged field,
and a positive, constant center at all later times. -/
theorem ramp_origin (n : ℕ) (i : ℤ) :
    (ramp 0 i).val = (if i = 0 then (reach:ℤ)-1 else 0) ∧
    (ramp n 0).val = (reach:ℤ)-1 := by
  simp only [ramp,lit,reach,delta,Nat.cast_zero]
  split_ifs <;> omega

/-- Alive propagation signals occupy exactly the
nonnegative part of the ramp up to Δ−2. The leftmost
nonzero cell takes the saturated value Δ. -/
theorem ramp_runs (n : ℕ) (i : ℤ) :
    running (ramp n i) ↔ 0 ≤ i ∧ i ≤ n ∧ i+1 < reach := by
  unfold running
  by_cases z : lit n i
  · simp only [ramp,ite_eq_left z]
    unfold lit at z
    rw [abs_of_nonneg (by omega)]
    omega
  · simp only [ramp,ite_eq_right z,abs_zero]
    unfold lit at z
    omega

/-- Each step of the literal algorithm generates
the next ramp. After the initial call the reset
timers are completely arbitrary. -/
theorem ramp_step (n : ℕ) (i : ℤ) (w : Counter coolTime)
    (k : n = 0 → i = 0 → w.val ≠ 1) :
    (freezeRaw (ramp n (i-1)) (ramp n i) (ramp n (i+1)) w).1 =
      ramp (n+1) i := by
  apply Subtype.ext
  by_cases l : running (ramp n (i-1))
  · rw [(from_left _ _ _ _ l).1]
    rw [ramp_runs] at l
    simp only [ramp,lit,reach,delta] at l ⊢
    split_ifs <;> omega
  by_cases v : running (ramp n (i+1))
  · rw [(from_right _ _ _ _ l v).1]
    rw [ramp_runs] at l v
    simp only [ramp,lit,reach,delta] at l v ⊢
    split_ifs <;> omega
  rw [from_neither _ _ _ _ l v]
  rw [ramp_runs] at l v
  simp only [ramp,lit,reach,delta] at l v ⊢
  split_ifs <;> omega

/-- The stationary nonzero profile after Δ steps
reproduces itself with no reset-timer assumption. -/
theorem ramp_holds (n : ℕ) (h : reach ≤ n) (i : ℤ) :
    ramp n i = ramp reach i := by
  apply Subtype.ext
  simp only [ramp,lit]
  split_ifs <;> omega

end
end Gacs.Paper.Fourteen
