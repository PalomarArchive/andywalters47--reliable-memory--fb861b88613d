module

public import Gacs.Printed.S07.First

/-! A first-hit test is paid at exactly the bound of 7.4,
using only the cells in the designated window. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} (A : Question q) (V : Rectangle) (b : ℝ≥0∞)

/-- Agreement of the rows through date n determines whether the
test is still waiting. -/
theorem waiting_known (n : ℕ) : determined n (waiting A V n) := by
  intro w v h
  apply propext
  unfold waiting
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  simp only [asked,enters,localRow,h j hj.le,h (j+1) hj]

/-- With equal pasts, only the current output letter at the tested
site can matter, and only if the update lies in the window. -/
theorem reserve_local : uses (region V) (reserve A V b) := by
  intro n
  induction n with
  | zero =>
    intro w v eq site
    rw [reserve_next,reserve_next,waiting_known A V 0 _ _ eq]
    by_cases h : waiting A V 0 v ∧ inside V 0
    · rw [ite_eq_left h,ite_eq_left h,site V.left h.2]
      simp only [localRow,eq 0 le_rfl]
    · rw [ite_eq_right h,ite_eq_right h]
      simp [reserve,achieved,waiting]
  | succ n ih =>
    intro w v eq site
    rw [reserve_next A V b _ w,reserve_next A V b _ v,waiting_known A V (n+1) _ _ eq]
    by_cases h : waiting A V (n+1) v ∧ inside V (n+1)
    · rw [ite_eq_left h,ite_eq_left h,site V.left h.2]
      simp only [localRow,eq (n+1) le_rfl]
    · rw [ite_eq_right h,ite_eq_right h]
      exact ih _ _ (fun j t => eq j (by omega)) (fun x _ => congrFun (eq _ le_rfl) x)

/-- The budget through the current date is independent of the new draws. -/
theorem reserve_past (n : ℕ) (w : Paths q) (u : Draw q) :
    reserve A V b n (replace n w u) = reserve A V b n w := by
  cases n with
  | zero => simp [reserve,achieved,waiting]
  | succ n =>
    exact reserve_local A V b n _ _ (fun j t => old w u (by omega))
      (fun x _ => congrFun (old w u le_rfl) x)

variable {P : Table q} {b : ℝ≥0∞}

/-- The first-hit process obeys the budget inequality at every date
and for every current path. The input triple need not be fixed in advance. -/
theorem first_budget (h : rateBound P A b) : Budget P (region V) b (reserve A V b) := by
  refine ⟨fun n => Measurable.ite (achieved_meas A V n) measurable_const
    (Measurable.ite (waiting_meas A V n) measurable_const measurable_const),
    fun _ => by simp [reserve,achieved,waiting],reserve_local A V b,?_⟩
  intro n w
  have wait (u : Draw q) : waiting A V n (replace n w u) = waiting A V n w :=
    waiting_known A V n _ _ fun _ t => old w u t
  have triple (u : Draw q) :
      localRow line (replace n w u) n V.left = localRow line w n V.left := by
    simp only [localRow,old w u le_rfl]
  by_cases on : waiting A V n w ∧ inside V n
  · have current : reserve A V b n w = b := by
      have no : ¬achieved A V n w := fun a => done_waiting A V a on.1
      simp [reserve,no,on.1]
    simp only [reserve_next,wait,ite_eq_left on,new,triple,current]
    exact answer_mean P A h V.left (localRow line w n V.left)
  · simp only [reserve_next,wait,ite_eq_right on,reserve_past,lintegral_const,
      measure_univ,mul_one,le_refl]

/-- The first-hit event has a certificate in the original rectangle.
Every successful path is paid no later than its top integer date. -/
theorem first_paid (h : rateBound P A b) : covers P (region V) (firstHit A V) b := by
  refine ⟨_,first_budget A V h,⌊V.high⌋₊,?_⟩
  rintro n hn w ⟨j,s⟩
  have l : j+1 ≤ ⌊V.high⌋₊ := Nat.le_floor (by simpa using s.2.1.1.2.2)
  have win : achieved A V n w := ⟨j,l.trans hn,s⟩
  simp [reserve,win]

/-- Every first-hit test of Example 7.5 has the certificate at the
printed maximum conditional probability. -/
theorem first_ceiling : covers P (region V) (firstHit A V) (ceiling P A) :=
  first_paid A V ((ceiling_iff P A _).mp le_rfl)

end
end Gacs.Printed.Seven
