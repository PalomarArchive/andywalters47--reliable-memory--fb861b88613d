module

public import Gacs.Strong.Partition

/-! A realization from fresh random tables. The distribution over tables
can correlate entries queried in mutually exclusive local contexts.
Tables at distinct sites and steps are independent. -/

@[expose] public section

namespace Gacs.Strong
open MeasureTheory ProbabilityTheory
noncomputable section

abbrev MapLetter (q : ℕ) := Triple q → Word q
abbrev Row (X : Type) (q : ℕ) := X → MapLetter q
abbrev Input (X : Type) (q : ℕ) := ℕ → Row X q

variable {X : Type} {q : ℕ}

def atomLaw (Q : Table q) (r : Triple q) : Measure (Word q) :=
  ∑ a, ENNReal.ofReal (Q.entry r a) • Measure.dirac a

instance atom_prob (Q : Table q) (r : Triple q) : IsProbabilityMeasure (atomLaw Q r) := by
  constructor
  simp only [atomLaw,sum_apply,smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Q.range r i).1),Q.total,ENNReal.ofReal_one]

/-- The categorical draw for a fixed input triple has exactly the
specified entry as its mass on each output. -/
theorem atom_value (Q : Table q) (r : Triple q) (a : Word q) :
    (atomLaw Q r).real {a} = Q.entry r a := by
  simp [atomLaw,Measure.real,Set.indicator,(Q.range r a).1]

def mapLaw (Q : Table q) : Measure (MapLetter q) := Measure.infinitePi (atomLaw Q)

instance map_prob (Q : Table q) : IsProbabilityMeasure (mapLaw Q) := by
  unfold mapLaw
  infer_instance

def realizes (ν : Measure (MapLetter q)) (Q : Table q) :=
  ∀ r a, ν.real {f | f r = a} = Q.entry r a

/-- Sampling one table of potential responses realizes each row of
the desired local transition matrix. -/
theorem map_realizes (Q : Table q) : realizes (mapLaw Q) Q := by
  intro r a
  exact ((measurePreserving_eval_infinitePi (atomLaw Q) r).measureReal_preimage
    (MeasurableSet.singleton a).nullMeasurableSet).trans (atom_value Q r a)

def rowLaw (X : Type) (ν : Measure (MapLetter q)) : Measure (Row X q) :=
  Measure.infinitePi (fun _ : X => ν)

instance row_prob (X : Type) (ν : Measure (MapLetter q)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rowLaw X ν) := by
  unfold rowLaw
  infer_instance

def inputLaw (X : Type) (ν : Measure (MapLetter q)) : Measure (Input X q) :=
  Measure.infinitePi (fun _ : ℕ => rowLaw X ν)

instance input_prob (X : Type) (ν : Measure (MapLetter q)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (inputLaw X ν) := by
  unfold inputLaw
  infer_instance

def evolve (v : View X) (a : Word q) (u : Input X q) : Path X q
  | 0 => fun _ => a
  | n+1 => fun i => u n i (evolve v a u n (v i).1,
      evolve v a u n (v i).2.1, evolve v a u n (v i).2.2)

/-- The trajectory is a measurable function of the entire input array. -/
theorem measurable_evolve (v : View X) (a : Word q) : Measurable (evolve v a) := by
  apply measurable_pi_iff.mpr
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    apply measurable_pi_iff.mpr
    intro i
    have hu : Measurable (fun u : Input X q => u n i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply n)
    have hv (j : X) : Measurable (fun u => evolve v a u n j) :=
      (measurable_pi_apply j).comp ih
    exact (measurable_of_finite (fun z : MapLetter q × Triple q => z.1 z.2)).comp
      (hu.prodMk ((hv _).prodMk ((hv _).prodMk (hv _))))

/-- Agreement on the noise layers before n ensures agreement on every
observable through row n, with no assumptions on later layers. -/
theorem causal (v : View X) (a : Word q) (u w : Input X q) (n : ℕ)
    (agree : ∀ j < n, u j = w j) : ∀ m ≤ n, evolve v a u m = evolve v a w m := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [evolve,agree m hm,ih (Nat.le_of_succ_le hm)]

def response (S : Finset X) (z : X → Triple q) (y : X → Word q) : Set (Row X q) :=
  {u | ∀ i ∈ S, u i (z i) = y i}

/-- The finite response cylinder in a fresh row is measurable. -/
theorem response_meas (S : Finset X) (z : X → Triple q) (y : X → Word q) :
    MeasurableSet (response S z y) := by
  simp only [response,Set.ofPred_forall]
  exact MeasurableSet.biInter S.countable_toSet (fun i _ =>
    measurableSet_eq_fun ((measurable_pi_apply (z i)).comp (measurable_pi_apply i))
      measurable_const)

variable {ν : Measure (MapLetter q)} [IsProbabilityMeasure ν] {Q : Table q}

/-- Evaluating fresh tables at predetermined input triples gives
exactly the product of the corresponding transition probabilities. -/
theorem response_mass (h : realizes ν Q) (S : Finset X) (z : X → Triple q)
    (y : X → Word q) :
    (rowLaw X ν).real (response S z y) = ∏ i ∈ S, Q.entry (z i) (y i) := by
  let A := fun i : X => {f : MapLetter q | f (z i) = y i}
  have hm (i) : MeasurableSet (A i) :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  change ((Measure.infinitePi (fun _ : X => ν)) ((S : Set X).pi A)).toReal = _
  rw [Measure.infinitePi_pi _ (fun i _ => hm i), ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => h (z i) (y i)

/-- The next input row factors from any measurable event known from
the actual path so far, including events involving infinitely many sites. -/
theorem fresh_row (v : View X) (a : Word q) (n : ℕ) {H : Set (Path X q)}
    (h : Past n H) (D : Set (Row X q)) (md : MeasurableSet D) :
    (inputLaw X ν).real ((evolve v a ⁻¹' H) ∩ {u | u n ∈ D}) =
      (inputLaw X ν).real (evolve v a ⁻¹' H) * (rowLaw X ν).real D := by
  let S := Finset.range n
  let T : Finset ℕ := {n}
  let left : Input X q → S → Row X q := fun u j => u j
  let right : Input X q → T → Row X q := fun u j => u j
  let fill : (S → Row X q) → Input X q := fun f j => if h : j ∈ S then f ⟨j,h⟩ else default
  have mf : Measurable fill := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j ∈ S
    · simp only [fill,dite_eq_left hj]
      exact measurable_pi_apply _
    · simp only [fill,dite_eq_right hj]
      exact measurable_const
  have indep : iIndepFun (fun j (u : Input X q) => u j) (inputLaw X ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => rowLaw X ν) (X := fun _ f => f)
      (fun _ => measurable_id)
  have sep : IndepFun left right (inputLaw X ν) :=
    indep.indepFun_finset S T (by simp [S,T]) (fun _ => measurable_pi_apply _)
  let j : T := ⟨n,by simp [T]⟩
  have eq : left ⁻¹' (fill ⁻¹' (evolve v a ⁻¹' H)) = evolve v a ⁻¹' H := by
    ext u
    have same := causal v a (fill (left u)) u n (fun i hi => by
      have his : i ∈ S := Finset.mem_range.mpr hi
      simp [fill,left,his])
    exact ⟨h.2 _ _ same,h.2 _ _ (fun m hm => (same m hm).symm)⟩
  have e := sep.measure_inter_preimage_eq_mul _ _
    ((h.1.preimage (measurable_evolve v a)).preimage mf)
    (md.preimage (measurable_pi_apply j))
  rw [eq] at e
  change inputLaw X ν ((evolve v a ⁻¹' H) ∩ {u | u n ∈ D}) =
    inputLaw X ν (evolve v a ⁻¹' H) * inputLaw X ν {u | u n ∈ D} at e
  have m : inputLaw X ν {u | u n ∈ D} = rowLaw X ν D :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => rowLaw X ν) n).measure_preimage
      md.nullMeasurableSet
  simp only [Measure.real,e,m,ENNReal.toReal_mul]


def history (v : View X) (a : Word q) (ν : Measure (MapLetter q)) : Measure (Path X q) :=
  (inputLaw X ν).map (evolve v a)

instance history_prob (v : View X) (a : Word q) : IsProbabilityMeasure (history v a ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_evolve v a).aemeasurable).mpr inferInstance

variable [Countable X]

/-- On a countable lattice, the random trajectory has the required
conditional transition products for every past event. -/
theorem evolve_runs (h : realizes ν Q) (v : View X) (a : Word q) :
    Runs v Q a (history v a ν) := by
  refine build_runs _ _ _ _ ?_ ?_
  · rw [history,ae_map_iff (measurable_evolve v a).aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    exact Filter.Eventually.of_forall fun _ => rfl
  intro n S y H hH z hz
  have eq : evolve v a ⁻¹' (H ∩ output n S y) =
      (evolve v a ⁻¹' H) ∩ {u | u n ∈ response S z y} := by
    ext u
    change (evolve v a u ∈ H ∧ ∀ x ∈ S, u n x (localRow v (evolve v a u) n x) = y x) ↔
      (evolve v a u ∈ H ∧ ∀ x ∈ S, u n x (z x) = y x)
    refine and_congr_right fun hu => forall_congr' fun i => forall_congr' fun hi => ?_
    rw [hz _ hu _ hi]
  have push (E) (me : MeasurableSet E) :
      (history v a ν).real E = (inputLaw X ν).real (evolve v a ⁻¹' E) := by
    rw [history,Measure.real,Measure.map_apply (measurable_evolve v a) me]
    rfl
  rw [push _ (hH.1.inter (measurable_output n S y)),push H hH.1,eq,
    fresh_row v a n hH _ (response_meas S z y),response_mass h]

/-- Every stochastic triple table admits a probability law on complete
histories from each specified uniform initial condition. -/
theorem runs_exists (v : View X) (Q : Table q) (a : Word q) :
    ∃ μ, Runs v Q a μ := ⟨_,evolve_runs (map_realizes Q) v a⟩

end
end Gacs.Strong
