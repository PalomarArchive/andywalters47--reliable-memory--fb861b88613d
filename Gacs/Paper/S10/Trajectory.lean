module

public import Gacs.Paper.S10.Example1017
public import Gacs.Paper.S03.Memory

/-! The discrete application of Example 10.17 uses the
actual probability space and filtration of the original PCA.
The added bit is adapted, and is off on all initial letters. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Paths MarkedRule Det Rand attach timeMark fair)
open Gacs.Strong (Word Triple Table line localRow)
variable {q : ℕ}


open Seven (backed filtration Ordinary)
variable (Tr : MarkedRule q) {x : ℤ} {t : Time}

/-- Agreement of the entire raw prefix implies agreement
of the robust state through that date. -/
theorem mark_prefix {w v : Paths (q+1)} (same : ∀ n ≤ ⌊t⌋₊, w n = v n)
    (x : ℤ) {r : Time} (h : r ≤ t) : mark Tr w x r = mark Tr v x r := by
  have le := Nat.floor_mono h
  unfold mark hold
  cases e : ⌊r⌋₊ with
  | zero => rw [rows,rows,same 0 (Nat.zero_le _)]
  | succ n =>
    rw [e] at le
    rw [rows,rows,localRow,localRow,same (n+1) le,same n ((Nat.le_succ n).trans le)]

/-- At the current date the entire marked configuration
is measurable in the original past. -/
theorem mark_known (t : Time) :
    Measurable[filtration (q+1) t] (fun w => atTime (mark Tr w) t) := by
  let _ : MeasurableSpace (Paths (q+1)) := filtration (q+1) t
  apply measurable_pi_iff.mpr
  intro x B h
  refine ⟨(mark_meas Tr x t) h,?_⟩
  intro w v eq k
  change mark Tr v x t ∈ B
  rw [← mark_prefix Tr eq x le_rfl]
  exact k

/-- Every real-interval event of the projected history
is already observable in the same filtration. -/
theorem mark_interval (a b : Time) (x : ℤ) (s : Base q) (le : b ≤ t) :
    Strong.Past ⌊t⌋₊ (constantOn (mark Tr) x a b s) := by
  let seen (n : ℕ) := ∃ r : Time, a ≤ r ∧ r < b ∧ ⌊r⌋₊ = n
  have eq : constantOn (mark Tr) x a b s =
      ⋂ n : ℕ, {w | seen n → rows Tr w n x = s} := by
    ext w
    constructor
    · intro h
      apply Set.mem_iInter.mpr
      rintro _ ⟨r,l,k,rfl⟩
      exact h r l k
    · exact fun h r l k => Set.mem_iInter.mp h _ ⟨r,l,k,rfl⟩
  constructor
  · rw [eq]
    apply MeasurableSet.iInter
    intro n
    by_cases e : seen n
    · simp only [e,true_implies]
      have m : Measurable (fun w => rows Tr w n x) := by
        simpa only [mark,hold,Nat.floor_natCast] using mark_meas Tr x n
      exact measurableSet_eq_fun m measurable_const
    · simp [e]
  · intro w v same h r l k
    rw [← mark_prefix Tr same x (k.le.trans le)]
    exact h r l k

def markedFiltration : Filtration (mark Tr) where
  know := filtration (q+1)
  increasing := (natural ℤ (q+1)).increasing
  inside := (natural ℤ (q+1)).inside
  observed := by
    intro t
    apply MeasurableSpace.generateFrom_le
    rintro B ⟨x,a,b,s,_,e,rfl⟩
    exact mark_interval Tr _ _ x s e

def markedHistory (μ : Measure (Paths (q+1))) [IsProbabilityMeasure μ] :
    RandomHistory (Paths (q+1)) ℤ (Base q) where
  law := μ
  prob := inferInstance
  path := mark Tr
  measurable := measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr (mark_meas Tr x)

/-- The homogeneous start is unchanged apart from appending
a zero auxiliary bit at every site. -/
theorem marked_start {w : Paths (q+1)} {z : Word (q+1)} (h : homogeneous z (hold w)) :
    ∀ x, mark Tr w x 0 = (z,false) := by
  intro x
  simp only [mark,hold,Nat.floor_zero,rows,(homogeneous_iff z w).mp h]

variable {Tr} {Q : Seven.Wide.Noise (q+1)} {μ : Measure (Paths (q+1))}
    [IsProbabilityMeasure μ] {ε : ℝ} (m : timeMark Tr)
    (p : 0 ≤ ε) (s : 4*ε ≤ 1/2) (h : Seven.Nearby Tr Q ε)
    (r : Seven.Wide.Obeys Strong.line Q μ)

include h r

/-- The full marked system obeys the joint disjoint-window
trajectory bound (7.7), with computations and restorations
tested simultaneously. -/
theorem bottom_ordinary :
    Ordinary ((bottom m p s).tests (mark Tr) (base_observable m p s)) μ
      (markedFiltration Tr).know :=
  Seven.ordinary_of_backed r (Seven.backed_of_paid μ (example1017 m p s h))

/-- The same system supports disjoint stopped tests charged
in advance, as needed for the repaired adaptive inequality. -/
theorem bottom_stopped {ι : Type} {I : Seven.Interval} {K : Finset ι}
    {u : ι → ℝ≥0∞} (C : ι → Seven.Selector (filtration (q+1)) I Condition)
    (cap : ∀ i ∈ K, ∀ w,
      Seven.b ((bottom m p s).tests (mark Tr) (base_observable m p s))
        ((C i).choose w).1 ≤ u i)
    (sep : ∀ w, Seven.disjointWindows K (fun i => (C i).choose w))
    {H : Set (Paths (q+1))} (known : Seven.earlier (filtration (q+1)) I.lo H) :
    μ (H ∩ Seven.jointEvent ((bottom m p s).tests (mark Tr) (base_observable m p s)) K C)
      ≤ μ H * ∏ i ∈ K, u i :=
  Seven.stopped r (Seven.backed_of_paid μ (example1017 m p s h)) C cap sep known

end
end Gacs.Paper.Ten
