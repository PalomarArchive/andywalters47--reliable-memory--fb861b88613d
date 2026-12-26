module

public import Gacs.Paper.S10.Trajectory

/-! Iterating Lemma 10.5 on the common path space. Level n
here means level n+1 in the printed amplifier. No existence of
the simulated states or of a causal upper decoder is used. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Paths MarkedRule Det Rand attach timeMark fair)
open Gacs.Strong (Word Triple Table line localRow)
variable {q : ℕ}


structure Scales where
  size : ℕ → Size
  first : size 0 = bottomSize
  step : ∀ n, Step (size n) (size (n+1))

variable (L : Scales) (Tr : MarkedRule q)

def islands : ℕ → Paths (q+1) → Marks
  | 0 => marks Tr
  | n+1 => fun w => lift (L.size n) (L.size (n+1)) (islands n w)

def radius : ℕ → ℤ
  | 0 => 1
  | n+1 => radius n + 5*(L.size (n+1)).B + 15*(L.size n).B

def future : ℕ → ℝ
  | 0 => 0
  | n+1 => future n + 5*(L.size (n+1)).T + 15*(L.size n).T

/-- Each iterated damage set is supported only at positive
times on every underlying history. -/
theorem islands_positive (n : ℕ) (w : Paths (q+1)) : positive (islands L Tr n w) := by
  induction n with
  | zero => exact base_positive Tr w
  | succ n ih => exact fun p h => ih p h.1

/-- Every iterated mark is determined by the original
histories within the explicit finite space and time bounds. -/
theorem islands_view (n : ℕ) : View (islands L Tr n) (radius L n) (future L n) := by
  induction n with
  | zero => exact base_view Tr
  | succ n ih => exact ih.up _ _ (L.step n)

/-- All restoration tests are measurable at every finite
level, including uncountably many possible dates in a test. -/
theorem islands_obs (n : ℕ) : Observations (L.size n) (islands L Tr n) :=
  (islands_view L Tr n).observations (islands_positive L Tr n) _

structure Prices (L : Scales) (ε : ℝ) where
  value : ℕ → ℝ
  initial : value 0 = 4*ε
  bounds : ∀ n, 0 ≤ value n ∧ value n ≤ 1
  recurrence : ∀ n,
    338^2 * (((L.size (n+1)).B:ℝ)/(L.size n).B *
      ((L.size (n+1)).T/(L.size n).T) * value n)^2 ≤ value (n+1)

variable {ε : ℝ} (A : Prices L ε) {Q : Seven.Wide.Noise (q+1)}

/-- All levels obey their local restoration charge for
the actual underlying table. Only the explicit numerical
hypotheses on the scales and prices remain here. -/
theorem islands_paid (h : Seven.Nearby Tr Q ε) (p : 0 ≤ ε) (n : ℕ) :
    restores Q (L.size n) (islands L Tr n) (ENNReal.ofReal (A.value n)) := by
  induction n with
  | zero => rw [L.first,A.initial]; exact base_restores h p
  | succ n ih =>
    exact lemma105 (L.step n) (A.bounds n).1 ih (A.recurrence n)

def stack : Seven.Tests (Paths (q+1)) (ℕ × Point) where
  bound i := ENNReal.ofReal (A.value i.1)
  unit i := ENNReal.ofReal_le_one.mpr (A.bounds i.1).2
  event i V := if V = window (L.size i.1) i.2 then
    hits (L.size i.1) (islands L Tr i.1) i.2 else ∅
  meas i V := by
    split
    · exact (islands_obs L Tr i.1).measurable i.2
    · exact MeasurableSet.empty
  empty i V e := by
    split
    · subst V
      exact Set.eq_empty_of_forall_notMem fun w h =>
        (hit_nonempty (islands_positive L Tr _ w) h).ne_empty e
    · rfl

/-- The estimates are simultaneous in the sense of §7.
In particular they may be multiplied for disjoint tests
at different levels. -/
theorem stack_paid (h : Seven.Nearby Tr Q ε) (p : 0 ≤ ε) :
    Seven.paid Q (stack L Tr A) := by
  intro i V
  simp only [stack]
  split
  · subst V
    exact islands_paid L Tr A h p i.1 i.2
  · exact Seven.impossible _ _ _

/-- In the true path law, the probability of damage in
any translated central rectangle obeys its assigned price,
without any additional assumption on the decoder. -/
theorem stack_bound (h : Seven.Nearby Tr Q ε) (p : 0 ≤ ε)
    {μ : Measure (Paths (q+1))} [IsProbabilityMeasure μ]
    (r : Seven.Wide.Obeys Strong.line Q μ) (n : ℕ) (c : Point) :
    μ (hits (L.size n) (islands L Tr n) c) ≤ ENNReal.ofReal (A.value n) := by
  have o := Seven.ordinary r (stack_paid L Tr A h p)
  simpa only [Seven.g,Seven.b,stack,ite_true] using
    Seven.single_bound _ o (.test (n,c),window (L.size n) c)

end
end Gacs.Paper.Ten
