module

public import Gacs.Paper.S07.Choices

/-! Example 7.5, pp. 62–63. Search for the first eligible transition
at the left-hand site of the rectangle on positive integer updates. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} (A : Question q) (V : Rectangle)

def inside (n : ℕ) := (V.left,(n:Time)+1) ∈ region V

def enters (K : SubsetMap q) (n : ℕ) (w : Paths q) :=
  w (n+1) V.left ∈ K (localRow line w n V.left)

def asked (n : ℕ) (w : Paths q) := inside V n ∧ enters V A.eligible n w

def waiting (n : ℕ) (w : Paths q) := ∀ j < n, ¬asked A V j w

def successful (n : ℕ) (w : Paths q) :=
  waiting A V n w ∧ asked A V n w ∧ enters V A.desired n w

def achieved (n : ℕ) (w : Paths q) := ∃ j < n, successful A V j w

def firstHit := {w : Paths q | ∃ j, successful A V j w}

def reserve (b : ℝ≥0∞) : Process q := fun n w =>
  if achieved A V n w then 1 else if waiting A V n w then b else 0

/-- A state-subset transition test is measurable even when the
set of allowed outputs depends on all three predecessor letters. -/
theorem enters_meas (K : SubsetMap q) (n : ℕ) :
    MeasurableSet {w | enters V K n w} :=
  measurableSet_setOfPred.mpr ((measurable_of_finite
    (fun p : Triple q × Word q => p.2 ∈ K p.1)).comp
      ((Strong.read_local line n V.left).prodMk (Strong.read_point (n+1) V.left)))

/-- The event of an eligible transition in a given step is measurable. -/
theorem asked_meas (n : ℕ) : MeasurableSet {w | asked A V n w} := by
  by_cases h : inside V n
  · simpa only [asked,h,true_and] using enters_meas V A.eligible n
  · simp [asked,h]

/-- The condition of still waiting through a date is measurable. -/
theorem waiting_meas (n : ℕ) : MeasurableSet {w | waiting A V n w} := by
  simp only [waiting,Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact (asked_meas A V j).compl

/-- Success exactly at the indicated first answer is measurable. -/
theorem successful_meas (n : ℕ) : MeasurableSet {w | successful A V n w} :=
  (waiting_meas A V n).inter ((asked_meas A V n).inter (enters_meas V A.desired n))

/-- Success by a given date is measurable. -/
theorem achieved_meas (n : ℕ) : MeasurableSet {w | achieved A V n w} := by
  simp only [achieved,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases l : j < n
  · simpa only [l,true_and] using successful_meas A V j
  · simp [l]

/-- Success at some first answer in the window is measurable. -/
theorem first_meas : MeasurableSet (firstHit A V) := by
  simp only [firstHit,Set.ofPred_exists]
  exact MeasurableSet.iUnion (successful_meas A V)

/-- Waiting to the next date means that no answer has yet occurred
and the new step does not answer either. -/
theorem waiting_next (n : ℕ) (w : Paths q) :
    waiting A V (n+1) w ↔ waiting A V n w ∧ ¬asked A V n w := by
  constructor
  · exact fun h => ⟨fun j t => h j (by omega),h n (by omega)⟩
  · rintro ⟨old,no⟩ j lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l | rfl
    · exact old j l
    · exact no

/-- A first success by the next date has either already occurred
or is the answer at that step. -/
theorem achieved_next (n : ℕ) (w : Paths q) :
    achieved A V (n+1) w ↔ achieved A V n w ∨ successful A V n w := by
  constructor
  · rintro ⟨j,l,h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with s | rfl
    · exact Or.inl ⟨j,s,h⟩
    · exact Or.inr h
  · rintro (⟨j,l,h⟩ | h)
    · exact ⟨j,by omega,h⟩
    · exact ⟨n,by omega,h⟩

/-- Success already recorded excludes still waiting. -/
theorem done_waiting {n : ℕ} {w : Paths q} (h : achieved A V n w) :
    ¬waiting A V n w := by
  obtain ⟨j,l,s⟩ := h
  exact fun a => a j l s.2.1

/-- For a waiting test, an in-window step uses exactly the
single-triple payoff of Definition 7.4. Otherwise the price stays put. -/
theorem reserve_next (b : ℝ≥0∞) (n : ℕ) (w : Paths q) :
    reserve A V b (n+1) w =
      if waiting A V n w ∧ inside V n then
        answer A b (localRow line w n V.left) (w (n+1) V.left)
      else reserve A V b n w := by
  by_cases wait : waiting A V n w
  · have no : ¬achieved A V n w := fun d => done_waiting A V d wait
    by_cases step : inside V n
    · by_cases hit : enters V A.eligible n w
      · simp only [reserve,achieved_next,no,false_or,successful,wait,asked,step,hit,
          true_and,waiting_next,not_true_eq_false,ite_false,ite_true,answer]
        simp only [enters] at hit ⊢
        by_cases s : w (n+1) V.left ∈ A.desired (localRow line w n V.left) <;> simp [hit,s]
      · simp only [reserve,achieved_next,no,false_or,successful,wait,asked,step,hit,
          true_and,false_and,waiting_next,not_false_eq_true,ite_false,ite_true,answer]
        unfold enters at hit
        rw [ite_eq_right hit]
    · simp [reserve,achieved_next,successful,waiting_next,asked,step]
  · simp [reserve,achieved_next,successful,waiting_next,wait]

end
end Gacs.Paper.Seven
