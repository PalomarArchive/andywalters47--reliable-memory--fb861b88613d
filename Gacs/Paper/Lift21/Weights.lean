module

public import Gacs.Paper.Lift21.Overlap

/-! D → 21.11, period margins. Translate the actual (11.2) and (14.5) ratios to the clock used in the contest. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Twelve Thirteen Fourteen

variable (s : Level) (L : ℕ)

/-- Time of R·L age ticks under the minimum dwell and p₁ calls per tick. -/
def clockMass : Time := s.low * (p₁:Time) * s.plan.R * L
def stride : Time := 159*clockMass s L/200
def ageTime (k : ℕ) : Time := s.high * (p₁:Time) * k

/-- A positive displayed length gives a positive stride. -/
theorem mass_pos (h : 0 < L) : 0 < clockMass s L := by
  have a := (limits s).2.2.1
  have b := s.plan.large
  have v : 0 < s.plan.R := by omega
  have w : 0 < p₁ := by decide
  unfold clockMass
  positivity

/-- The smaller stage duration, including a one-thousandth
allowance for displacement of the reading date, covers the stride. -/
theorem early_pay {l : ℕ} (h : 4*L ≤ 5*l) :
    stride s L + clockMass s L/1000 ≤ clockMass s l := by
  have u : (4:Time)*L ≤ 5*l := by exact_mod_cast h
  have g : 4*clockMass s L ≤ 5*clockMass s l := by
    unfold clockMass
    convert mul_le_mul_of_nonneg_left u (zero_le : 0 ≤ s.low * (p₁:Time) * s.plan.R)
      using 1 <;> ring
  have v : 0 ≤ clockMass s L := zero_le
  unfold stride
  rify at g v ⊢
  linarith

/-- A size ≤ 5L/4 gives a duration ≤ 15/8 of the nominal time
even with the larger physical dwell. -/
theorem long_pay {l : ℕ} (h : 4*l ≤ 5*L) :
    8*ageTime s (s.plan.R*l) ≤ 15*clockMass s L := by
  have u : (4:Time)*l ≤ 5*L := by exact_mod_cast h
  have g := (limits s).2.2.2.2
  have z := mul_le_mul g u zero_le zero_le
  unfold ageTime clockMass
  rw [Nat.cast_mul]
  convert mul_le_mul_of_nonneg_left z (zero_le : 0 ≤ (p₁:Time)*s.plan.R) using 1 <;> ring

/-- The next decision of a comparable opponent arrives inside
the lag required by the four-choice argument. -/
theorem late_pay {l : ℕ} (h : 4*l ≤ 5*L) :
    5*(ageTime s (s.plan.R*l) + clockMass s L/1000) ≤ 12*stride s L := by
  have p := long_pay s L h
  have v : 0 ≤ clockMass s L := zero_le
  unfold stride
  rify at p v ⊢
  linarith

/-- Each eroded end of a stage exceeds a tenth of the declared R
times size, measured with maximum dwell, plus clock displacement. -/
theorem trim_pay (v : 0 < L) {l : ℕ} (h : 4*l ≤ 5*L) :
    ageTime s (s.plan.R*l)/10 + clockMass s L/1000 < 6*stride s L/25 := by
  have p := long_pay s L h
  have k := mass_pos s L v
  unfold stride
  rify at p k ⊢
  linarith

end
end Gacs.Paper.Lift21
