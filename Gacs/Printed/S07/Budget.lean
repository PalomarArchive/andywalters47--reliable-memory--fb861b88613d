module

public import Gacs.Printed.S07.Regenerate

/-! Prove the deterministic-window condition (7.7) from a local
conditional expectation estimate. The same estimate can later be
used to repair the adaptive selection step in §7.2. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

abbrev Region := Set (ℤ × Time)
abbrev Process (q : ℕ) := ℕ → Paths q → ℝ≥0∞

variable {q : ℕ} {P : Table q} {V : Region} {b : ℝ≥0∞} {F : Process q}

def uses (V : Region) (F : Process q) :=
  ∀ (n : ℕ) (w v : Paths q), (∀ j ≤ n, w j = v j) →
    (∀ x, (x,(n:Time)+1) ∈ V → w (n+1) x = v (n+1) x) → F (n+1) w = F (n+1) v

structure Budget (P : Table q) (V : Region) (b : ℝ≥0∞) (F : Process q) : Prop where
  meas : ∀ n, Measurable (F n)
  initial : ∀ w, F 0 w = b
  support : uses V F
  step : ∀ n w, (∫⁻ u, F (n+1) (replace n w u) ∂source P) ≤ F n w

def pays (F : Process q) (D : Set (Paths q)) :=
  ∃ N, ∀ n ≥ N, ∀ w ∈ D, 1 ≤ F n w

def covers (P : Table q) (V : Region) (D : Set (Paths q)) (b : ℝ≥0∞) :=
  ∃ F, Budget P V b F ∧ pays F D

/-- Every budget is determined by the history through the current row. -/
theorem adapted (B : Budget P V b F) (n : ℕ) : determined n (F n) := by
  cases n with
  | zero => exact fun w v _ => (B.initial w).trans (B.initial v).symm
  | succ n =>
    exact fun w v h => B.support n w v (fun j t => h j (by omega))
      (fun x _ => congrFun (h (n+1) le_rfl) x)

/-- A process charged only to a later region cannot grow at earlier dates. -/
theorem before_region (B : Budget P V b F) {t : Time}
    (later : ∀ z ∈ V, t < z.2) (n : ℕ) (hn : (n : Time) ≤ t) (w : Paths q) : F n w ≤ b := by
  induction n with
  | zero => exact (B.initial w).le
  | succ n ih =>
    have e (u : Draw q) : F (n+1) (replace n w u) = F (n+1) w := by
      refine B.support n _ _ (fun _ j => old w u j) ?_
      intro x inV
      have l := later (x,(n:Time)+1) inV
      exact False.elim (l.not_ge (by simpa using hn))
    have s := B.step n w
    simp only [e,lintegral_const,measure_univ,mul_one] at s
    exact s.trans (ih ((Nat.cast_le.mpr (Nat.le_succ _)).trans hn))

variable {μ : Measure (Paths q)} [IsProbabilityMeasure μ]

/-- Conditional on any event known through date n, the expected
next budget does not exceed its present expectation on that event. -/
theorem budget_step (r : PCA P (canonical μ) (natural ℤ q)) (B : Budget P V b F)
    (n : ℕ) {H : Set (Paths q)} (past : Past n H) :
    (∫⁻ w in H, F (n+1) w ∂μ) ≤ ∫⁻ w in H, F n w ∂μ := by
  have a : determined (n+1) (H.indicator (F (n+1))) := by
    intro w v h
    have e : w ∈ H ↔ v ∈ H :=
      ⟨past.2 _ _ (fun k t => h k (by omega)),
       past.2 _ _ (fun k t => (h k (by omega)).symm)⟩
    simp only [Set.indicator_apply,e,adapted B _ _ _ h]
  rw [← lintegral_indicator past.1,← lintegral_indicator past.1,
    one_step r n _ ((B.meas _).indicator past.1) a]
  apply lintegral_mono
  intro w
  have e (u : Draw q) : replace n w u ∈ H ↔ w ∈ H :=
    ⟨past.2 _ _ (fun _ t => old w u t),past.2 _ _ (fun _ t => (old w u t).symm)⟩
  by_cases hw : w ∈ H
  · simp only [Set.indicator_apply,e,hw,ite_true]
    exact B.step n w
  · simp [e,hw]

/-- A paid event has the stated probability bound after every
earlier history event, including an event of probability zero. -/
theorem conditional (r : PCA P (canonical μ) (natural ℤ q))
    {D : Set (Paths q)} (h : covers P V D b) (md : MeasurableSet D)
    {u : Time} (later : ∀ z ∈ V, u ≤ z.2)
    {H : Set (Paths q)} (known : earlier (natural ℤ q).know u H) :
    μ (H ∩ D) ≤ μ H * b := by
  obtain ⟨F,B,N,pay⟩ := h
  have root : ∃ l, Past l H ∧ ∀ w, F l w ≤ b := by
    rcases known with rfl | ⟨t,lt,mt⟩
    · exact ⟨0,⟨MeasurableSet.univ,fun _ _ _ h => h⟩,fun w => (B.initial w).le⟩
    · exact ⟨⌊t⌋₊,mt,before_region B (fun z hz => lt.trans_le (later z hz))
        _ (Nat.floor_le zero_le)⟩
  obtain ⟨l,past,initial⟩ := root
  have bound (m : ℕ) : (∫⁻ w in H, F (l+m) w ∂μ) ≤ μ H * b := by
    induction m with
    | zero =>
      refine (lintegral_mono (g := fun _ => b) initial).trans ?_
      rw [setLIntegral_const,mul_comm]
    | succ m ih =>
      exact (budget_step r B (l+m) ⟨past.1,fun w v eq =>
        past.2 w v fun j t => eq j (by omega)⟩).trans ih
  have m := past.1.inter md
  rw [← one_mul (μ (H ∩ D)),← lintegral_indicator_const m (1:ℝ≥0∞)]
  refine le_trans ?_ (bound N)
  rw [← lintegral_indicator past.1]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ H ∩ D
  · rw [Set.indicator_of_mem hw,Set.indicator_of_mem hw.1]
    exact pay _ (by omega) _ hw.2
  · rw [Set.indicator_of_notMem hw]
    exact zero_le

end
end Gacs.Printed.Seven
