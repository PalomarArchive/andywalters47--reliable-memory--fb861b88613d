module

public import Gacs.Printed.S07.Conditions

/-! §7.1. The conditional product formula in 2.14 identifies the
law of an entire next row over any event from the past. Resample that
row using the independent tables already used to realize 2.14. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ}

abbrev Paths (q : ℕ) := Path ℤ q
abbrev Draw (q : ℕ) := Row ℤ q
abbrev Symbols (q : ℕ) := ℤ → Word q

def source (P : Table q) := rowLaw ℤ (mapLaw P)

instance (P : Table q) : IsProbabilityMeasure (source P) := by
  unfold source
  infer_instance

def renew (n : ℕ) (w : Paths q) (u : Draw q) : Symbols q :=
  fun x => u x (localRow line w n x)

def prefixRows (n : ℕ) (w : Paths q) : Paths q := fun j => w (min j n)

def literal (n : ℕ) (w : Paths q) := (prefixRows n w,w (n+1))
def supplied (n : ℕ) (z : Paths q × Draw q) := (prefixRows n z.1,renew n z.1 z.2)

/-- Retaining rows through n and filling later dates with that
last row gives a measurable function of the path. -/
theorem prefix_meas (n : ℕ) : Measurable (prefixRows (q := q) n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- Pulling any measurable history event back through the prefix
map gives an event in the past, even for infinitely many sites. -/
theorem prefix_past (n : ℕ) {H : Set (Paths q)} (h : MeasurableSet H) :
    Past n (prefixRows n ⁻¹' H) := by
  refine ⟨h.preimage (prefix_meas n),fun w u same mem => ?_⟩
  have e : prefixRows n w = prefixRows n u := funext fun j => same _ (min_le_right j n)
  change prefixRows n u ∈ H
  exact e ▸ (show prefixRows n w ∈ H from mem)

/-- Simultaneous generation of the next letters is measurable
in both the old path and independent response tables. -/
theorem renew_meas (n : ℕ) :
    Measurable (fun z : Paths q × Draw q => renew n z.1 z.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h : Measurable (fun z : Paths q × Draw q => (z.2 i,localRow line z.1 n i)) :=
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      ((Strong.read_local line n i).comp measurable_fst)
  exact (measurable_of_finite (fun z : Strong.MapLetter q × Triple q => z.1 z.2)).comp h

/-- The real pair of past and following row is measurable. -/
theorem literal_meas (n : ℕ) : Measurable (literal (q := q) n) :=
  (prefix_meas n).prodMk (measurable_pi_apply _)

/-- The regenerated pair is measurable as well. -/
theorem supplied_meas (n : ℕ) : Measurable (supplied (q := q) n) :=
  ((prefix_meas n).comp measurable_fst).prodMk (renew_meas n)

def pattern (S : Finset ℤ) (y : Symbols q) : Set (Symbols q) :=
  (S : Set ℤ).pi fun i => {y i}

/-- A finite symbol pattern can be tested measurably. -/
theorem pattern_meas (S : Finset ℤ) (y : Symbols q) : MeasurableSet (pattern S y) :=
  MeasurableSet.pi S.countable_toSet fun _ _ => measurableSet_singleton _

variable (P : Table q) {μ : Measure (Paths q)} [IsProbabilityMeasure μ]

/-- With no assumption on initialization, a path measure obeying
Definition 2.14 has precisely this finite output law. -/
theorem pattern_real (h : PCA P (canonical μ) (natural ℤ q))
    (n : ℕ) (S : Finset ℤ) (y : Symbols q) (H : Set (Paths q)) (past : Past n H) :
    μ.real (H ∩ Strong.output n S y) =
      ∫ w in H, ∏ x ∈ S, P.entry (localRow line w n x) (y x) ∂μ := by
  have e := h.product n S y H ((past_iff n H).mpr past)
  rw [successor_eq] at e
  simp only [canonical,conditionalRow,transition_line] at e
  exact e

/-- With an independent row of response tables, the probability of
the same output pattern over the same past event is identical. -/
theorem regenerate_pattern (h : PCA P (canonical μ) (natural ℤ q))
    (n : ℕ) {H : Set (Paths q)} (mh : MeasurableSet H) (S : Finset ℤ) (y : Symbols q) :
    μ (literal n ⁻¹' (H ×ˢ pattern S y)) =
      μ.prod (source P) (supplied n ⁻¹' (H ×ˢ pattern S y)) := by
  let E := prefixRows n ⁻¹' H
  have past := prefix_past n mh
  let f := fun w : Paths q => ∏ i ∈ S, P.entry (localRow line w n i) (y i)
  have mf : Measurable f := Finset.measurable_prod S fun i _ =>
    (measurable_of_finite (fun z => P.entry z (y i))).comp (Strong.read_local _ _ _)
  have pos : 0 ≤ᵐ[μ.restrict E] f := Filter.Eventually.of_forall fun w =>
    Finset.prod_nonneg fun i _ => (P.range _ _).1
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real (E ∩ Strong.output n S y) = _
  rw [pattern_real P h n S y E past,
    integral_eq_lintegral_of_nonneg_ae pos mf.aestronglyMeasurable,
    ← lintegral_indicator past.1,
    Measure.prod_apply ((mh.prod (pattern_meas S y)).preimage (supplied_meas n))]
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ E
  · rw [Set.indicator_of_mem hw]
    have eq : Prod.mk w ⁻¹' supplied n ⁻¹' (H ×ˢ pattern S y) =
        Strong.response S (localRow line w n) y := by
      ext u
      exact and_iff_right hw
    rw [eq]
    have e := Strong.response_mass (Strong.map_realizes P) S (localRow line w n) y
    unfold source f
    rw [← e,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [Set.indicator_of_notMem hw]
    have eq : Prod.mk w ⁻¹' supplied n ⁻¹' (H ×ˢ pattern S y) = ∅ := by
      ext u
      exact iff_of_false (fun v => hw v.1) (fun v => v)
    rw [eq,measure_empty]

end
end Gacs.Printed.Seven
