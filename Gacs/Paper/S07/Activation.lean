module

public import Gacs.Paper.S07.Allocation

/-! §7.3. A selection may consume the predetermined upper bound
of its individual charge, on each possible prefix. A selection
does not trigger a refund if it turns out to cost less. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section


variable {q : ℕ} {P : Noise q} {α : Type} {J : Interval}
    (S : Selector (filtration q) J α) (d : ℝ≥0∞) (F : Condition α → Process q)

def activated : Process q :=
  fun n w => if ready S n w then F (S.choose w) n w else d

/-- A selection has no effect before the first update. -/
theorem activated_zero (w) : activated S d F 0 w = d := by
  simp [activated,ready]

/-- The budget after activation only uses the test chosen
on the old prefix, even if the path is then resampled. -/
theorem active_row (n : ℕ) (w) (u : Draw q) :
    activated S d F (n+1) (replace n w u) =
      if ready S (n+1) w then F (S.choose w) (n+1) (replace n w u) else d := by
  have e : ∀ j ≤ n, w j = replace n w u j := fun j l => (old w u l).symm
  rw [activated,← ready_same S _ e]
  split
  · rename_i h
    rw [choice_same S n e h]
  · rfl

variable {V : Region} {p : Condition α → ℝ≥0∞}

/-- The selected process is a valid budget in the containing
region, and its fresh variables are allocated to the single
rectangle chosen on the current path. -/
theorem activate (B : ∀ c, Budget P (region c.2) (p c) (F c))
    (cap : ∀ w, p (S.choose w) ≤ d) (sub : ∀ w, region (S.choose w).2 ⊆ V) :
    Budget P V d (activated S d F) ∧ allocated (activated S d F)
      (fun w => region (S.choose w).2) := by
  constructor
  · refine ⟨?_,activated_zero S d F,?_,?_⟩
    · rintro (_ | n)
      · simpa only [funext (activated_zero S d F)] using
          (measurable_const : Measurable (fun _ : Paths q => d))
      · exact Measurable.ite (ready_past S n).1
          (selected_meas S (fun c => F c (n+1)) (fun c => (B c).meas _)) measurable_const
    · intro n w v e h
      simp only [activated,← ready_same S n e]
      split
      · rename_i r
        rw [choice_same S n e r]
        exact (B _).support n _ _ e fun x hx => h x (sub w hx)
      · rfl
    · intro n w
      have mono : ready S n w → ready S (n+1) w := fun a =>
        lt_of_lt_of_le a (Nat.cast_le.mpr (Nat.le_succ _))
      by_cases r : ready S (n+1) w
      · simp only [active_row,ite_eq_left r]
        refine ((B (S.choose w)).step n w).trans ?_
        rw [activated]
        split
        · exact le_rfl
        · rename_i h
          exact (before_region (B _) (strictly_after S w) n (le_of_not_gt h) w).trans (cap w)
      · simp only [active_row,ite_eq_right r,Wide.upper_const]
        rw [activated,ite_eq_right (mt mono r)]
  · intro n w u v e
    simp only [onRow,active_row]
    split
    · refine (B _).support n _ _ (fun j l => (old w u l).trans (old w v l).symm) ?_
      intro x hx
      rw [new,new,e x hx]
    · rfl

end
end Gacs.Paper.Seven
