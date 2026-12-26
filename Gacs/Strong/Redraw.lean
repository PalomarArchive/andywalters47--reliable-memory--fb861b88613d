module

public import Gacs.Strong.Rectangles
public import Mathlib.Tactic.Ring

/-! Independent replacements on top of an intrinsically stochastic PCA.
The base and replacement kernels need not agree and neither is assumed
deterministic. A full-support redraw yields strictly positive rates. -/

@[expose] public section

namespace Gacs.Strong
open MeasureTheory
noncomputable section

abbrev Rate := Set.Icc (0 : ℝ) 1

variable {X : Type} {q d : ℕ}

def mixture (P D : Table q) (p : Rate) : Table q where
  entry r y := (1-p.val) * P.entry r y + p.val * D.entry r y
  range r y := by
    have hp := sub_nonneg.mpr p.property.2
    exact ⟨add_nonneg (mul_nonneg hp (P.range r y).1)
      (mul_nonneg p.property.1 (D.range r y).1),
      (add_le_add (mul_le_of_le_one_right hp (P.range r y).2)
        (mul_le_of_le_one_right p.property.1 (D.range r y).2)).trans (by linarith)⟩
  total r := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,P.total,D.total]
    ring

def Positive (P : Table q) : Prop := ∀ r y, 0 < P.entry r y

/-- Every entry of the mixed table differs by at most the flag rate. -/
theorem mixed_near (P D : Table q) (p : Rate) : Near P (mixture P D p) p.val := by
  intro r y
  have h : |D.entry r y - P.entry r y| ≤ 1 := by
    obtain ⟨d₁,d₂⟩ := D.range r y
    obtain ⟨p₁,p₂⟩ := P.range r y
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show (mixture P D p).entry r y - P.entry r y =
      p.val * (D.entry r y - P.entry r y) by simp only [mixture]; ring,
    abs_mul,abs_of_nonneg p.property.1]
  exact mul_le_of_le_one_right p.property.1 h

/-- A replacement kernel with full support enforces strictly positive
entries as soon as the probability of a flag is positive. -/
theorem mixed_positive (P D : Table q) (p : Rate) (hp : 0 < p.val)
    (hD : Positive D) : Positive (mixture P D p) := by
  intro r y
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr p.property.2) (P.range r y).1)
    (mul_pos hp (hD r y))

def uniform (q : ℕ) : Table q where
  entry _ _ := 1 / scale q
  range _ _ := ⟨div_nonneg zero_le_one (zero_le_one.trans (scale_ge q)),
    div_le_self zero_le_one (scale_ge q)⟩
  total _ := by
    have hp : 0 < scale q := zero_lt_one.trans_le (scale_ge q)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change scale q * (1 / scale q) = 1
    rw [one_div,mul_inv_cancel₀ hp.ne']

/-- The context-independent uniform replacement assigns positive
probability to every letter, including the intended one. -/
theorem uniform_positive (q : ℕ) : Positive (uniform q) :=
  fun _ _ => div_pos zero_lt_one (zero_lt_one.trans_le (scale_ge q))

def coinLaw (p : Rate) : Measure Bool :=
  ENNReal.ofReal (1-p.val) • Measure.dirac false + ENNReal.ofReal p.val • Measure.dirac true

instance coin_prob (p : Rate) : IsProbabilityMeasure (coinLaw p) := by
  constructor
  simp [coinLaw, ← ENNReal.ofReal_add (sub_nonneg.mpr p.property.2) p.property.1]

/-- The switch is off with probability 1−p and on with probability p. -/
theorem coin_mass (p : Rate) :
    (coinLaw p).real {false} = 1-p.val ∧ (coinLaw p).real {true} = p.val := by
  simp [coinLaw,Measure.real,Set.indicator, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2),
    ENNReal.toReal_ofReal p.property.1]

abbrev Toss (q : ℕ) := Bool × MapLetter q × MapLetter q

def tossLaw (P D : Table q) (p : Rate) : Measure (Toss q) :=
  (coinLaw p).prod ((mapLaw P).prod (mapLaw D))

instance toss_prob (P D : Table q) (p : Rate) : IsProbabilityMeasure (tossLaw P D p) := by
  unfold tossLaw
  infer_instance

def switched (t : Toss q) := if t.1 then t.2.2 else t.2.1

def switchedLaw (P D : Table q) (p : Rate) : Measure (MapLetter q) :=
  (tossLaw P D p).map switched

instance switched_prob (P D : Table q) (p : Rate) :
    IsProbabilityMeasure (switchedLaw P D p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite switched).aemeasurable).mpr
    inferInstance

/-- The law of one switched table realizes precisely the convex mixture.
Both response tables and the flag are independent before switching. -/
theorem switched_realizes (P D : Table q) (p : Rate) :
    realizes (switchedLaw P D p) (mixture P D p) := by
  intro r y
  let A : Set (MapLetter q) := {f | f r = y}
  let keep : Set (Toss q) := {false} ×ˢ (A ×ˢ Set.univ)
  let replace : Set (Toss q) := {true} ×ˢ (Set.univ ×ˢ A)
  have eq : switched ⁻¹' A = keep ∪ replace := by
    ext t
    rcases t with ⟨f,t,u⟩
    cases f <;> simp [keep,replace,switched]
  have disj : Disjoint keep replace := Set.disjoint_prod.mpr (Or.inl (by simp))
  change ((tossLaw P D p).map switched A).toReal = _
  rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,eq]
  change (tossLaw P D p).real (keep ∪ replace) = _
  rw [measureReal_union disj MeasurableSet.of_discrete]
  unfold keep replace tossLaw
  rw [measureReal_prod_prod,measureReal_prod_prod,measureReal_prod_prod,
    measureReal_prod_prod,probReal_univ,probReal_univ,(coin_mass p).1,(coin_mass p).2,
    mul_one,one_mul, show (mapLaw P).real A = _ from map_realizes P r y,
    show (mapLaw D).real A = _ from map_realizes D r y]
  rfl

abbrev Tosses (X : Type) (q : ℕ) := ℕ × X → Toss q

def iid (X : Type) (P D : Table q) (p : Rate) : Measure (Tosses X q) :=
  Measure.infinitePi (fun _ : ℕ × X => tossLaw P D p)

instance iid_prob (X : Type) (P D : Table q) (p : Rate) :
    IsProbabilityMeasure (iid X P D p) := by
  unfold iid
  infer_instance

/-- All finite cylinders of independent triples have the indicated
product probabilities, allowing distinct tests at every site and time. -/
theorem iid_cylinder (P D : Table q) (p : Rate) (S : Finset (ℕ × X))
    (B : ℕ × X → Set (Toss q)) :
    (iid X P D p).real {ω | ∀ i ∈ S, ω i ∈ B i} =
      ∏ i ∈ S, (tossLaw P D p).real (B i) := by
  change ((Measure.infinitePi (fun _ : ℕ × X => tossLaw P D p)) ((S : Set (ℕ × X)).pi B)).toReal = _
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), ENNReal.toReal_prod]
  rfl

/-- Exactly p raised to the size of a finite set is the probability
that every one of its updates is flagged. The redraw can agree. -/
theorem iid_flags (P D : Table q) (p : Rate) (S : Finset (ℕ × X)) :
    (iid X P D p).real {ω | ∀ i ∈ S, (ω i).1 = true} = p.val ^ S.card := by
  let A : Set (Toss q) := {true} ×ˢ Set.univ
  have e : A = {t | t.1 = true} := by ext; simp [A]
  have m : (tossLaw P D p).real A = p.val := by
    rw [tossLaw, show A = ({true} : Set Bool) ×ˢ Set.univ from rfl,
      measureReal_prod_prod, probReal_univ,mul_one,(coin_mass p).2]
  have h := iid_cylinder P D p S (fun _ => A)
  simp only [m,Finset.prod_const] at h
  rw [e] at h
  exact h

def arrange (ω : Tosses X q) : Input X q := fun n i => switched (ω (n,i))

/-- The switched field is a measurable function of the raw triples. -/
theorem arrange_meas : Measurable (arrange (X := X) (q := q)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ =>
    (measurable_of_finite switched).comp (measurable_pi_apply _)

/-- Switching and grouping by time has exactly the independent row
law used to construct trajectories. -/
theorem arrange_law (X : Type) (P D : Table q) (p : Rate) :
    (iid X P D p).map arrange = inputLaw X (switchedLaw P D p) := by
  let f : Tosses X q → ℕ × X → MapLetter q := fun ω i => switched (ω i)
  have mf : Measurable f := measurable_pi_iff.mpr fun _ =>
    (measurable_of_finite switched).comp (measurable_pi_apply _)
  have e : (iid X P D p).map f = Measure.infinitePi (fun _ : ℕ × X => switchedLaw P D p) :=
    Measure.infinitePi_map_pi _ (f := fun _ => switched) (fun _ => measurable_of_finite _)
  change (iid X P D p).map ((MeasurableEquiv.curry ℕ X (MapLetter q)) ∘ f) = _
  rw [← Measure.map_map (MeasurableEquiv.curry ℕ X (MapLetter q)).measurable mf,e]
  exact Measure.infinitePi_map_curry (fun _ : ℕ => fun _ : X => switchedLaw P D p)

def trial (v : View X) (a : Word q) (ω : Tosses X q) : Path X q := evolve v a (arrange ω)

/-- In a raw trial the next symbol is generated by the fresh base
table unless flagged, when the fresh replacement table is used instead. -/
theorem trial_step (v : View X) (a : Word q) (ω : Tosses X q) (n : ℕ) (i : X) :
    trial v a ω (n+1) i =
      if (ω (n,i)).1 then (ω (n,i)).2.2 (localRow v (trial v a ω) n i)
      else (ω (n,i)).2.1 (localRow v (trial v a ω) n i) := by
  change switched (ω (n,i)) (localRow v (trial v a ω) n i) = _
  unfold switched
  split <;> rfl

/-- The actual independent-switch experiment has the exact transition
law of the mixed table on every countable lattice. -/
theorem trial_runs [Countable X] (v : View X) (a : Word q) (P D : Table q) (p : Rate) :
    Runs v (mixture P D p) a ((iid X P D p).map (trial v a)) := by
  change Runs v (mixture P D p) a ((iid X P D p).map (evolve v a ∘ arrange))
  rw [← Measure.map_map (measurable_evolve v a) arrange_meas,
    arrange_law]
  exact evolve_runs (switched_realizes P D p) v a

/-- The general memory assertion gives its stated constants for the
literal independent-replacement experiment, with probabilities taken
on the raw flag and table coordinates rather than the path space. -/
theorem iid_consequence [Countable X] {v : View X} {P : Table q} {F : Field q d} {c : ℝ}
    (h : Remembers v P F c) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ s, ∃ a, read F a = s ∧
      ∀ (p : Rate), 0 < p.val → p.val ≤ δ → ∀ (D : Table q) (x : X) (n : ℕ), 0 < n →
        (iid X P D p).real {ω | read F (trial v a ω n x) ≠ s} <
          (n : ℝ) ^ (-c) + C * p.val := by
  obtain ⟨C,δ,hC,hδ,h1,h⟩ := h
  refine ⟨C,δ,hC,hδ,h1,fun s => ?_⟩
  obtain ⟨a,ha,acc⟩ := h s
  refine ⟨a,ha,fun p hp small D x n hn => ?_⟩
  have e := (acc p.val hp small _ (mixed_near P D p)).2 _ (trial_runs v a P D p) x n hn
  have m : Measurable (trial v a) := (measurable_evolve v a).comp arrange_meas
  have me : MeasurableSet {w : Path X q | read F (w n x) ≠ s} :=
    (read_point n x) (MeasurableSet.of_discrete (s := {y | read F y ≠ s}))
  rw [Measure.real,Measure.map_apply m me] at e
  exact e

end
end Gacs.Strong
