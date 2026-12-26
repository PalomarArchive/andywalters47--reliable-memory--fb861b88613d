module

public import Gacs.Printed.S07.Four

/-! Conditional masses in the four-letter counterexample.
No independence of overlapping windows or prior rows is assumed. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} {P : Table q} {μ : Measure (Paths q)} [IsProbabilityMeasure μ]

def occur (K : SubsetMap q) (n : ℕ) :=
  {w : Paths q | w (n+1) 0 ∈ K (localRow line w n 0)}

/-- A local transition at time n+1 is known by that time. -/
theorem occur_known (K : SubsetMap q) (n : ℕ) : Past (n+1) (occur K n) := by
  refine ⟨enters_meas firstBox K n,?_⟩
  intro w v eq h
  change v (n+1) 0 ∈ K (localRow line v n 0)
  simpa only [localRow,eq n (Nat.le_succ _),eq (n+1) le_rfl] using
    (show w (n+1) 0 ∈ K (localRow line w n 0) from h)

/-- A local set of outputs with the same mass at every predecessor
has exactly that probability after every past event. -/
theorem same_mass (run : PCA P (canonical μ) (natural ℤ q)) (K : SubsetMap q)
    {p : ℝ≥0∞} (h : ∀ r, probability P r (K r) = p)
    (n : ℕ) {H : Set (Paths q)} (past : Past n H) :
    μ (H ∩ occur K n) = p * μ H := by
  let D := H ∩ occur K n
  let F := D.indicator (fun _ => (1:ℝ≥0∞))
  have m : MeasurableSet D := past.1.inter (occur_known K n).1
  have prior : Past (n+1) D := by
    refine ⟨m,fun w v eq mem => ?_⟩
    exact ⟨past.2 w v (fun j l => eq j (by omega)) mem.1,(occur_known K n).2 _ _ eq mem.2⟩
  have a : determined (n+1) F := by
    intro w v eq
    have e : w ∈ D ↔ v ∈ D := ⟨prior.2 w v eq,prior.2 v w fun j l => (eq j l).symm⟩
    simp only [F,Set.indicator_apply,e]
  have localEq (w : Paths q) :
      ∫⁻ u, F (replace n w u) ∂source P = H.indicator (fun _ => p) w := by
    have oldH (u : Draw q) : replace n w u ∈ H ↔ w ∈ H :=
      ⟨past.2 _ _ (fun _ t => old w u t),past.2 _ _ (fun _ t => (old w u t).symm)⟩
    by_cases hw : w ∈ H
    · let r := localRow line w n 0
      let E := {u : Draw q | u 0 r ∈ K r}
      have me : MeasurableSet E := MeasurableSet.of_discrete.preimage
        ((measurable_pi_apply r).comp (measurable_pi_apply (0:ℤ)))
      have e : (fun u => F (replace n w u)) = E.indicator (fun _ => (1:ℝ≥0∞)) := by
        funext u
        have prev : localRow line (replace n w u) n 0 = r := by
          simp only [r,localRow,old w u le_rfl]
        simp only [F,D,Set.indicator_apply,Set.mem_inter_iff,oldH,hw,true_and,occur,
          Set.mem_ofPred_eq,new,prev,E,r]
      rw [e,lintegral_indicator_const me,one_mul,Set.indicator_of_mem hw]
      exact (response_probability P 0 r (K r)).trans (h r)
    · simp [F,D,oldH,hw]
  change μ D = _
  rw [← one_mul (μ D),← lintegral_indicator_const m (1:ℝ≥0∞)]
  rw [one_step run n F (measurable_const.indicator m) a]
  simp_rw [localEq]
  exact lintegral_indicator_const past.1 p

variable {ν : Measure (Paths 2)} [IsProbabilityMeasure ν]

/-- A single-bit flip in the first update has probability one half. -/
theorem early_mass (run : PCA four (canonical ν) (natural ℤ 2)) :
    ν early = ENNReal.ofReal (1/2) := by
  have h := same_mass run singleFlip.eligible eligible_mass 0 (H := Set.univ)
    ⟨MeasurableSet.univ,fun _ _ _ t => t⟩
  rw [Set.univ_inter,measure_univ,mul_one] at h
  exact h

/-- The first selected event on the integer reading has probability one quarter. -/
theorem marked_mass (run : PCA four (canonical ν) (natural ℤ 2)) :
    ν marked = ENNReal.ofReal (1/4) := by
  have h := same_mass run singleFlip.desired (fun r => four_singleton r _) 1 (H := Set.univ)
    ⟨MeasurableSet.univ,fun _ _ _ t => t⟩
  rw [Set.univ_inter,measure_univ,mul_one] at h
  exact h

/-- The literal real-time scan adds a prior guard, leaving one
eighth probability on the first selected event. -/
theorem guarded_mass (run : PCA four (canonical ν) (natural ℤ 2)) :
    ν (marked ∩ earlyᶜ) = ENNReal.ofReal (1/8) := by
  have m : Past 1 early := occur_known singleFlip.eligible 0
  have mp : Past 1 earlyᶜ :=
    ⟨m.1.compl,fun w v eq no yes => no (m.2 _ _ (fun j l => (eq j l).symm) yes)⟩
  have half : ν earlyᶜ = ENNReal.ofReal (1/2) := by
    rw [measure_compl m.1 (measure_ne_top _ _),measure_univ,early_mass run,
      ← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1/2)]
    norm_num
  have e : ν (earlyᶜ ∩ marked) = ENNReal.ofReal (1/4) * ν earlyᶜ :=
    same_mass run singleFlip.desired (fun r => four_singleton r _) 1 mp
  rw [Set.inter_comm,e,half,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end
end Gacs.Printed.Seven
