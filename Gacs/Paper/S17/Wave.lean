module

public import Gacs.Paper.S17.ClockConnection

/-! 17.2 → the required Finish condition. Derive the clock values during a healthy synchronous interval under the real 13.3 delay, through an interval longer than Purge. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

/-- Number of completed March increments at distance d after t calls. -/
def laps (d t : ℕ) := (t-65*d)/132

/-- Residual of the existing March counter, including its
65-call reload while a nearer neighbor is still blocking. -/
def owed (d t : ℕ) :=
  if t ≤ 67 then 132-t else if t < 65*d+67 then 65 else 132-(t-65*d)%132

def ready (d t : ℕ) := 65*d+67 ≤ t
def span : ℕ := 8712
def origin (s : Level) : ℕ := s.U-67
def since (s : Level) (d t : ℕ) := origin s + laps d t
def dist (s : Level) (x : ℤ) := (x-center s).natAbs

/-- An outward step is at most one full increment behind. -/
theorem layer_at (d t : ℕ) :
    laps (d+1) t ≤ laps d t ∧ laps d t ≤ laps (d+1) t + 1 := by
  unfold laps
  omega

/-- While the count is low, the nearer neighbor permits
March exactly when the first arriving signal has reached d. -/
theorem hot (h : owed d t ≤ 65) :
    (0 < d → (laps (d-1) t = laps d t + 1 ↔ ready d t)) ∧
    (ready d t → laps (d+1) t = laps d t) ∧ (d = 0 → ready d t) := by
  unfold laps ready
  unfold owed at h
  split_ifs at h <;> omega

/-- The closed formula obeys the actual delay recurrence,
including each inhibited low-count read. -/
theorem wave_clock (d t : ℕ) :
    0 < owed d t ∧
    (laps d (t+1) = if owed d t = 1 ∧ ready d t then laps d t+1 else laps d t) ∧
    (owed d (t+1) = if owed d t ≤ 65 ∧ ¬ready d t then 65
      else if owed d t = 1 then 132 else owed d t - 1) := by
  unfold laps ready owed
  split_ifs <;> omega

/-- The horizon is long enough even with the worst ratio
between upper and lower dwells used in the discrete proof. -/
theorem paid (s : Level) : 5700*s.high < (span:Time)*s.low := by
  have e := (limits s).2.2.2.2
  have a := (limits s).2.2.1
  unfold span
  simp only [← NNReal.coe_lt_coe,← NNReal.coe_le_coe, NNReal.coe_mul,NNReal.coe_zero,
    NNReal.coe_ofNat,NNReal.coe_natCast] at a e ⊢
  norm_num
  linarith

/-- Before the chosen date every cell is past the decision
stage, while none can yet trigger Finish. -/
theorem warm (h : 70 ≤ s.Q) (e : t < span) :
    s.process < since s d t ∧ since s d t < s.U-1 := by
  unfold span at e
  unfold since origin laps Level.U Level.stop Level.growing
  omega

end
end Gacs.Paper.Seventeen.Turn
