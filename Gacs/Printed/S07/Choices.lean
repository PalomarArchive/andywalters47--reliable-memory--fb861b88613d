module

public import Gacs.Printed.S07.Products

/-! §7.1, Definition 7.4. The output set and the designated subset
may both depend on the actual input triple. The maximum counts
an impossible question as contributing zero. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ}

abbrev SubsetMap (q : ℕ) := Triple q → Set (Word q)

structure Question (q : ℕ) where
  eligible : SubsetMap q
  desired : SubsetMap q
  sub : ∀ r, desired r ⊆ eligible r

variable (P : Table q) (A : Question q)

def allowed (K : SubsetMap q) :=
  ∀ r s, s ∈ K r → s ≠ r.2.1 ∧ 0 < P.entry r s

structure Choice (P : Table q) extends Question q where
  possible : allowed P eligible

/-- The smaller subset automatically obeys (7.10) as well. -/
theorem desired_allowed (C : Choice P) : allowed P C.desired :=
  fun r s h => C.possible r s (C.sub r h)

def probability (r : Triple q) (S : Set (Word q)) := Strong.atomLaw P r S

/-- The categorical probability of a finite subset is precisely
the sum of its specified transition masses. -/
theorem probability_sum (r : Triple q) (S : Set (Word q)) :
    probability P r S = ∑ s ∈ S.toFinset, ENNReal.ofReal (P.entry r s) := by
  unfold probability Strong.atomLaw
  rw [sum_apply]
  have eq : S.toFinset = Finset.univ.filter (fun s => s ∈ S) := by ext; simp
  rw [eq,Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s ∈ S <;> simp [Measure.dirac_apply,Set.indicator,h]

def ratio (r : Triple q) :=
  probability P r (A.desired r) / probability P r (A.eligible r)

def ceiling := ⨆ r, ratio P A r

/-- An impossible conditioning set has an impossible subset,
and we assign zero to that entry of the maximum. -/
theorem ratio_zero (r : Triple q) (h : probability P r (A.eligible r) = 0) :
    ratio P A r = 0 := by
  have e : probability P r (A.desired r) = 0 :=
    le_zero_iff.mp ((measure_mono (A.sub r)).trans h.le)
  rw [ratio,e,ENNReal.zero_div]

/-- The maximum in 7.4 is at most one. -/
theorem ceiling_le : ceiling P A ≤ 1 := by
  apply iSup_le
  intro r
  by_cases z : probability P r (A.eligible r) = 0
  · rw [ratio_zero _ _ _ z]; exact zero_le_one
  rw [ratio,ENNReal.div_le_iff z (measure_ne_top _ _),one_mul]
  exact measure_mono (A.sub r)

def rateBound (b : ℝ≥0∞) :=
  ∀ r, probability P r (A.desired r) ≤ b * probability P r (A.eligible r)

/-- The maximum in 7.4 is the least valid bound for every input
triple. This version uses no division in the local inequality. -/
theorem ceiling_iff (b : ℝ≥0∞) : ceiling P A ≤ b ↔ rateBound P A b := by
  rw [ceiling,iSup_le_iff]
  apply forall_congr'
  intro r
  by_cases z : probability P r (A.eligible r) = 0
  · have e : probability P r (A.desired r) = 0 :=
      le_zero_iff.mp ((measure_mono (A.sub r)).trans z.le)
    rw [ratio_zero _ _ _ z,e]
    simp
  · exact ENNReal.div_le_iff z (measure_ne_top _ _)

/-- The response table at one site, evaluated at the actual
triple, has the stated categorical law on every subset. -/
theorem response_probability (x : ℤ) (r : Triple q) (S : Set (Word q)) :
    source P {u | u x r ∈ S} = probability P r S := by
  have test := measurePreserving_eval_infinitePi (Strong.atomLaw P) r
  have get := measurePreserving_eval_infinitePi (fun _ : ℤ => mapLaw P) x
  exact (get.measure_preimage
    ((MeasurableSet.of_discrete (s := S)).preimage test.measurable).nullMeasurableSet).trans
    (test.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet)

def answer (b : ℝ≥0∞) (r : Triple q) (s : Word q) : ℝ≥0∞ :=
  if s ∈ A.eligible r then if s ∈ A.desired r then 1 else 0 else b

/-- Waiting keeps the original price, a designated answer pays one,
and a rejected answer pays zero. The conditional mean is at most
the original price, even in the zero-price case. -/
theorem answer_mean {b : ℝ≥0∞} (h : rateBound P A b) (x : ℤ) (r : Triple q) :
    (∫⁻ u, answer A b r (u x r) ∂source P) ≤ b := by
  let D : Set (Draw q) := {u | u x r ∈ A.desired r}
  let H : Set (Draw q) := {u | u x r ∈ A.eligible r}
  have m : Measurable (fun u : Draw q => u x r) :=
    (measurable_pi_apply r).comp (measurable_pi_apply x)
  have md : MeasurableSet D := MeasurableSet.of_discrete.preimage m
  have mh : MeasurableSet H := MeasurableSet.of_discrete.preimage m
  have e : (fun u : Draw q => answer A b r (u x r)) =
      fun u => D.indicator (fun _ => (1:ℝ≥0∞)) u + Hᶜ.indicator (fun _ => b) u := by
    funext u
    by_cases hit : u x r ∈ A.eligible r
    · simp [answer,D,H,hit,Set.indicator_apply]
    · have no : u x r ∉ A.desired r := fun a => hit (A.sub r a)
      simp [answer,D,H,hit,no]
  have le : source P D ≤ b * source P H := by
    unfold D H
    rw [response_probability,response_probability]
    exact h r
  rw [e,lintegral_add_left (measurable_const.indicator md),
    lintegral_indicator_const md,lintegral_indicator_const mh.compl,one_mul]
  refine (add_le_add_left le _).trans ?_
  rw [← mul_add,prob_add_prob_compl mh,mul_one]

end
end Gacs.Printed.Seven
