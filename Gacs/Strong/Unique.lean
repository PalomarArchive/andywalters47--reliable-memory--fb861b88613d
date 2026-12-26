module

public import Gacs.Strong.Paths

/-! Uniqueness of the entire path measure of a fixed stochastic table.
Work backward on events determined by a finite space-time window.
No spatial invariance or ergodicity of the law is assumed. -/

@[expose] public section

namespace Gacs.Strong
open MeasureTheory
open scoped Classical
noncomputable section

variable {X : Type} {q : ℕ} {v : View X} {a : Word q} {Q : Table q}
    {μ ν : Measure (Path X q)} {n : ℕ} {S : Finset X} {H : Set (Path X q)}

def Window (n : ℕ) (S : Finset X) (H : Set (Path X q)) : Prop :=
  MeasurableSet H ∧ ∀ w u, (∀ m ≤ n, ∀ i ∈ S, w m i = u m i) → (w ∈ H ↔ u ∈ H)

/-- A window event is a past event through its last row. -/
theorem window_past (h : Window n S H) : Past n H :=
  ⟨h.1,fun w u e => (h.2 w u fun m hm i _ => congrFun (e m hm) i).mp⟩

def expand (v : View X) (S : Finset X) :=
  S ∪ S.image (fun i => (v i).1) ∪ S.image (fun i => (v i).2.1) ∪
    S.image (fun i => (v i).2.2)

/-- Including the information about input triples in a window only
adds the three sets of queried predecessors to its spatial support. -/
theorem window_part (v : View X) (h : Window n S H) (p : S → Triple q) :
    Window n (expand v S) (part v n S H p) := by
  refine ⟨(part_past v _ _ (window_past h) p).1,fun w u e => ?_⟩
  have a := h.2 w u (fun m hm i hi => e m hm i (by simp [expand,hi]))
  have b : pattern v n S w = pattern v n S u := by
    funext i
    have ei (j) (hj : j ∈ expand v S) := e n le_rfl j hj
    have first : (v i).1 ∈ expand v S := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property)))
    have middle : (v i).2.1 ∈ expand v S := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property))
    have last : (v i).2.2 ∈ expand v S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property)
    simp only [pattern,localRow,ei _ first,ei _ middle,ei _ last]
  simp only [part,Set.mem_inter_iff,Set.mem_ofPred_eq,a,b]

def setRow (y : S → Word q) (i : X) : Word q :=
  if hi : i ∈ S then y ⟨i,hi⟩ else default

def cut (n : ℕ) (H : Set (Path X q)) (y : S → Word q) :=
  (fun w => Function.update w (n+1) (setRow y)) ⁻¹' H

/-- Prescribing the final row reduces the temporal support of any
window event by one step. -/
theorem window_cut (h : Window (n+1) S H) (y : S → Word q) : Window n S (cut n H y) := by
  refine ⟨h.1.preimage (measurable_update'.comp (measurable_id.prodMk measurable_const)),?_⟩
  intro w u e
  apply h.2
  intro m hm i hi
  by_cases last : m = n+1
  · simp [last]
  · simp [Function.update_of_ne last,e m (by omega) i hi]

/-- The pieces indexed by the queried last-row words form a disjoint
union of the original window event. -/
theorem window_sum [IsProbabilityMeasure μ] (h : Window (n+1) S H) :
    μ.real H = ∑ y : S → Word q, μ.real (cut n H y ∩ output n S (setRow y)) := by
  let E := fun y : S → Word q => cut n H y ∩ output n S (setRow y)
  have dis : Pairwise (Function.onFun Disjoint E) := by
    intro y z ne
    refine Set.disjoint_left.mpr fun w a b => ne ?_
    funext i
    simpa [setRow,i.property] using (a.2 i i.property).symm.trans (b.2 i i.property)
  have eqw (w : Path X q) (y : S → Word q) (hw : w ∈ output n S (setRow y)) :
      w ∈ H ↔ w ∈ cut n H y := by
    apply h.2
    intro m _ i hi
    by_cases last : m = n+1
    · simp only [last,Function.update_self,hw i hi]
    · simp [Function.update_of_ne last]
  have eq : H = ⋃ y, E y := by
    ext w
    rw [Set.mem_iUnion]
    constructor
    · intro hw
      let y : S → Word q := fun i => w (n+1) i
      have hy : w ∈ output n S (setRow y) := fun i hi => by simp [setRow,y,hi]
      exact ⟨y,(eqw _ _ hy).mp hw,hy⟩
    · rintro ⟨y,hy⟩
      exact (eqw w y hy.2).mpr hy.1
  conv_lhs => rw [eq]
  exact measureReal_iUnion_fintype dis (fun y =>
    (window_cut h y).1.inter (measurable_output _ _ _))

/-- Uniform starts fix every event in the initial row. -/
theorem window_base (r : Runs v Q a μ) (h : Window 0 S H) :
    μ.real H = if (fun _ _ => a) ∈ H then 1 else 0 := by
  let : IsProbabilityMeasure μ := r.1
  have eq := h.2
  have e : H =ᵐ[μ] { _w : Path X q | (fun _ _ => a) ∈ H } := by
    filter_upwards [r.2.1] with w hw
    apply eq w
    intro m hm i _
    simp [show m = 0 by omega,hw]
  rw [measureReal_congr e]
  by_cases E : (fun _ _ => a) ∈ H <;> simp [E]

/-- Any two path laws with the same start and table assign each finite
window exactly the same probability. -/
theorem window_unique (r : Runs v Q a μ) (s : Runs v Q a ν) (h : Window n S H) :
    μ.real H = ν.real H := by
  let : IsProbabilityMeasure μ := r.1
  let : IsProbabilityMeasure ν := s.1
  induction n generalizing S H with
  | zero => rw [window_base r h,window_base s h]
  | succ n ih =>
    rw [window_sum h,window_sum (μ := ν) h]
    apply Finset.sum_congr rfl
    intro y _
    have past := window_past (window_cut h y)
    rw [output,r.2.2 _ _ _ _ past,s.2.2 _ _ _ _ past,
      partition_integral μ v n S past (fun i z => Q.entry z (setRow y i)),
      partition_integral ν v n S past (fun i z => Q.entry z (setRow y i))]
    exact Finset.sum_congr rfl fun p _ => by rw [ih (window_part v (window_cut h y) p)]

/-- Agreement on all finite windows determines the full probability
measure on the space of histories. -/
theorem runs_unique (r : Runs v Q a μ) (s : Runs v Q a ν) : μ = ν := by
  let : IsProbabilityMeasure μ := r.1
  let : IsProbabilityMeasure ν := s.1
  let e := (MeasurableEquiv.curry ℕ X (Word q)).symm
  let M := μ.map e
  let N := ν.map e
  let D (I : Finset (ℕ × X)) := M.map (fun f (i : I) => f i.val)
  have first : IsProjectiveLimit M D := fun _ => rfl
  have second : IsProjectiveLimit N D := by
    intro I
    let pick := fun (f : ℕ × X → Word q) (i : I) => f i.val
    have m : Measurable pick := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    change (ν.map e).map pick = (μ.map e).map pick
    rw [Measure.map_map m e.measurable,Measure.map_map m e.measurable]
    ext A hA
    have me := m.comp e.measurable
    rw [Measure.map_apply me hA,Measure.map_apply me hA]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    apply window_unique s r (n := I.sup Prod.fst) (S := I.image Prod.snd)
    refine ⟨hA.preimage me,fun w u eq => ?_⟩
    have x : pick (e w) = pick (e u) := by
      funext i
      exact eq i.val.1 (Finset.le_sup i.property) _ (Finset.mem_image_of_mem _ i.property)
    simp only [Set.mem_preimage,Function.comp_apply,x]
  have eq := first.unique second
  exact (e.map_apply_eq_iff_map_symm_apply_eq.mp eq).trans
    ((e.map_apply_eq_iff_map_symm_apply_eq (μ := ν)).mp rfl).symm

/-- Every compatible law on a countable lattice is precisely the
constructed history law. No choice of favorable path law remains. -/
theorem runs_iff [Countable X] :
    Runs v Q a μ ↔ μ = history v a (mapLaw Q) := by
  constructor
  · exact fun r => runs_unique r (evolve_runs (map_realizes Q) v a)
  · rintro rfl
    exact evolve_runs (map_realizes Q) v a

end
end Gacs.Strong
