module

public import Gacs.StrongStatement
public import Mathlib.Probability.Independence.InfinitePi

/-! Resolving a finite set of read neighborhoods into finitely many
past events. No assumption of independence of overlapping inputs. -/

@[expose] public section

namespace Gacs.Strong
open MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

variable {X : Type} {q : ℕ}

def output (n : ℕ) (S : Finset X) (y : X → Word q) : Set (Path X q) :=
  {w | ∀ x ∈ S, w (n+1) x = y x}

def fixedOn (v : View X) (n : ℕ) (S : Finset X) (H : Set (Path X q)) (z : X → Triple q) :=
  ∀ w ∈ H, ∀ x ∈ S, localRow v w n x = z x

def pattern (v : View X) (n : ℕ) (S : Finset X) (w : Path X q) (i : S) : Triple q :=
  localRow v w n i

def part (v : View X) (n : ℕ) (S : Finset X) (H : Set (Path X q)) (p : S → Triple q) :=
  H ∩ {w | pattern v n S w = p}

open Classical in
def extendPattern {S : Finset X} (p : S → Triple q) (i : X) :=
  if hi : i ∈ S then p ⟨i,hi⟩ else default

/-- Evaluation at a chosen site and date is measurable on full paths. -/
theorem read_point (n : ℕ) (i : X) : Measurable (fun w : Path X q => w n i) :=
  (measurable_pi_apply i).comp (measurable_pi_apply n)

/-- The triple fed into an update is a measurable observable. -/
theorem read_local (v : View X) (n : ℕ) (i : X) :
    Measurable (fun w : Path X q => localRow v w n i) :=
  (read_point _ _).prodMk ((read_point _ _).prodMk (read_point _ _))

/-- A prescribed finite next-row pattern is a measurable event. -/
theorem measurable_output (n : ℕ) (S : Finset X) (y : X → Word q) :
    MeasurableSet (output n S y) := by
  simp only [output, Set.ofPred_forall]
  exact MeasurableSet.biInter S.countable_toSet
    (fun i _ => measurableSet_eq_fun (read_point _ i) measurable_const)

/-- Specifying all input triples in addition to a past event is still
decidable from that past, even for overlapping neighborhoods. -/
theorem part_past (v : View X) (n : ℕ) (S : Finset X) {H : Set (Path X q)}
    (h : Past n H) (p : S → Triple q) : Past n (part v n S H p) := by
  have hm : Measurable (pattern (q := q) v n S) :=
    measurable_pi_iff.mpr fun _ => read_local _ _ _
  refine ⟨h.1.inter (measurableSet_eq_fun hm measurable_const),?_⟩
  intro w u e hw
  refine ⟨h.2 w u e hw.1,?_⟩
  change pattern v n S u = p
  rw [← show pattern v n S w = p from hw.2]
  funext x
  simp only [pattern,localRow,e n le_rfl]

/-- Each member of the partition fixes every input used by the query. -/
theorem part_fixed (v : View X) (n : ℕ) (S : Finset X) (H : Set (Path X q))
    (p : S → Triple q) : fixedOn v n S (part v n S H p) (extendPattern p) := by
  intro w hw i hi
  have e := congrFun (show pattern v n S w = p from hw.2) ⟨i,hi⟩
  simpa [pattern,extendPattern,hi] using e

/-- Splitting over finite input patterns leaves the event mass unchanged. -/
theorem partition_mass (μ : Measure (Path X q)) [IsProbabilityMeasure μ]
    (v : View X) (n : ℕ) (S : Finset X) {H E : Set (Path X q)}
    (h : Past n H) (me : MeasurableSet E) :
    μ.real (H ∩ E) = ∑ p, μ.real (part v n S H p ∩ E) := by
  have union : H ∩ E = ⋃ p, part v n S H p ∩ E := by
    ext w
    simp [part, and_assoc]
  rw [union]
  refine measureReal_iUnion_fintype ?_ (fun p => (part_past v n S h p).1.inter me)
  intro a b ne
  exact Set.disjoint_left.mpr fun _ ha hb => ne (ha.1.2.symm.trans hb.1.2)

/-- A product weight depending on finitely many input triples has an
integral equal to the sum of its constant values on the partition,
each multiplied by the mass of that part. -/
theorem partition_integral (μ : Measure (Path X q)) [IsProbabilityMeasure μ]
    (v : View X) (n : ℕ) (S : Finset X) {H : Set (Path X q)}
    (h : Past n H) (f : X → Triple q → ℝ) :
    (∫ w in H, ∏ i ∈ S, f i (localRow v w n i) ∂μ) =
    ∑ p, μ.real (part v n S H p) * ∏ i ∈ S, f i (extendPattern p i) := by
  let g : Path X q → ℝ := fun w => ∏ i ∈ S, f i (localRow v w n i)
  let k : (S → Triple q) → ℝ := fun p => ∏ i ∈ S, f i (extendPattern p i)
  let A := part v n S H
  have m (p) : MeasurableSet (A p) := (part_past v n S h p).1
  have union : H = ⋃ p, A p := by ext w; simp [A,part]
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro a b ne
    exact Set.disjoint_left.mpr fun _ ha hb => ne (ha.2.symm.trans hb.2)
  have eq (p) : Set.EqOn g (fun _ => k p) (A p) :=
    fun w hw => Finset.prod_congr rfl (fun i hi =>
      congrArg (f i) (part_fixed v n S H p w hw i hi))
  have intg (p) : IntegrableOn g (A p) μ :=
    (integrable_const (k p)).integrableOn.congr_fun (eq p).symm (m p)
  change (∫ w in H, g w ∂μ) = _
  conv_lhs => rw [union,integral_iUnion_fintype m disj intg]
  apply Finset.sum_congr rfl
  intro p _
  rw [setIntegral_congr_fun (m p) (eq p),setIntegral_const,smul_eq_mul]

/-- For a past event with fixed input triples the conditional law in
the statement specializes to an exact finite product. -/
theorem frozen {μ : Measure (Path X q)} {v : View X} {Q : Table q} {a : Word q}
    (r : Runs v Q a μ) (n : ℕ) (S : Finset X) (y : X → Word q)
    (H : Set (Path X q)) (h : Past n H) (z : X → Triple q) (fix : fixedOn v n S H z) :
    μ.real (H ∩ output n S y) = μ.real H * ∏ x ∈ S, Q.entry (z x) (y x) := by
  rw [output,r.2.2 n S y H h]
  have eq : Set.EqOn (fun w => ∏ x ∈ S, Q.entry (localRow v w n x) (y x))
      (fun _ => ∏ x ∈ S, Q.entry (z x) (y x)) H :=
    fun w hw => Finset.prod_congr rfl fun x hx => by rw [fix w hw x hx]
  rw [setIntegral_congr_fun h.1 eq,setIntegral_const,smul_eq_mul]

/-- Conversely, proving those products on every fixed-input event
suffices for the entire history-law clause, with arbitrary past events. -/
theorem build_runs (μ : Measure (Path X q)) [IsProbabilityMeasure μ] (v : View X)
    (Q : Table q) (a : Word q) (start : ∀ᵐ w ∂μ, w 0 = fun _ => a)
    (proof : ∀ (n : ℕ) (S : Finset X) (y : X → Word q) H, Past n H →
      ∀ z, fixedOn v n S H z → μ.real (H ∩ output n S y) =
        μ.real H * ∏ x ∈ S, Q.entry (z x) (y x)) : Runs v Q a μ := by
  refine ⟨inferInstance,start,fun n S y H h => ?_⟩
  change μ.real (H ∩ output n S y) = _
  rw [partition_mass μ v n S h (measurable_output n S y),
    partition_integral μ v n S h (fun x r => Q.entry r (y x))]
  exact Finset.sum_congr rfl fun p _ => proof n S y _ (part_past v n S h p)
    _ (part_fixed v n S H p)

end
end Gacs.Strong
