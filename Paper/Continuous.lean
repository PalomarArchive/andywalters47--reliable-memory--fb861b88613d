module

public import Paper.ContinuousStatement
public import Paper.Results
public import CheckStrong32

/-! # Memory in continuous time

The definitions of `Paper/ContinuousStatement.lean` are written again from
Mathlib, and are shown here to be those of the library. `Paper/SmallNoise.lean` proves Theorems D and E. -/

@[expose] public section

namespace Memory
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

variable {q d : ℕ}

def RateMatrix.toLib (R : RateMatrix q) : Gacs.Paper.Rates q := ⟨R.rate,R.nonneg,R.center⟩
def RateMatrix.ofLib (R : Gacs.Paper.Rates q) : RateMatrix q := ⟨R.entry,R.nonneg,R.diagonal⟩

theorem fine_iff (R : RateMatrix q) (δ : ℝ) : R.Fine δ ↔ Gacs.Paper.smallStep R.toLib δ := Iff.rfl

/-- The two ways to write the sliced matrix agree. -/
theorem slice_toLib (R : RateMatrix q) {δ : ℝ} (h : R.Fine δ) :
    (R.slice h).toLib = Gacs.Paper.discretize R.toLib h := by
  unfold Matrix.toLib RateMatrix.slice Gacs.Paper.discretize
  congr 1

/-- The trajectories of the sliced matrix are those of the library. -/
theorem sliced_iff (R : RateMatrix q) {δ : ℝ} (h : R.Fine δ) (a : State q) (μ : Measure (History ℤ q)) :
    Trajectory line (R.slice h) a μ ↔ Gacs.Strong.Runs Gacs.Strong.line (Gacs.Paper.discretize R.toLib h) a μ :=
  (trajectory_iff line (R.slice h) a μ).trans
    (Iff.of_eq (congrArg (fun P => Gacs.Strong.Runs Gacs.Strong.line P a μ) (slice_toLib R h)))

/-- The process is the one of the library. -/
theorem process_iff (R : RateMatrix q) (a : State q) (ν : Measure (ℝ≥0 → ℤ → State q)) :
    Process R a ν ↔ Gacs.Paper.Continuous.Limit R.toLib a ν :=
  and_congr_right fun _ =>
    ⟨fun k I y δ h μ z r => k I y δ h μ z fun j => (sliced_iff R (h j) a (μ j)).mpr (r j),
      fun k I y δ h μ z r => k I y δ h μ z fun j => (sliced_iff R (h j) a (μ j)).mp (r j)⟩

/-- The process exists for all rates and starts, and there is only one law of the values at finitely many places and
times: the word "the process" in Theorems D and E is justified. -/
theorem process_exists (R : RateMatrix q) (a : State q) : ∃ ν, Process R a ν := by
  obtain ⟨ν,h⟩ := Gacs.Paper.Continuous.exists_all q R.toLib a
  exact ⟨ν,(process_iff R a ν).mpr h⟩

theorem process_unique (R : RateMatrix q) (a : State q) {ν ν' : Measure (ℝ≥0 → ℤ → State q)}
    (h : Process R a ν) (h' : Process R a ν') (I : Finset (ℝ≥0 × ℤ)) (y : ℝ≥0 × ℤ → State q) :
    ν.real {w | ∀ p ∈ I, w p.1 p.2 = y p} = ν'.real {w | ∀ p ∈ I, w p.1 p.2 = y p} := by
  obtain ⟨b,bp,small⟩ := Gacs.Paper.sufficiently_small R.toLib
  let δ : ℕ → ℝ := fun k => b / ((k:ℝ)+1)
  have fine (k : ℕ) : R.Fine (δ k) :=
    small _ (by positivity) (div_le_self bp.le (by have := k.cast_nonneg (α := ℝ); linarith))
  choose μ run using fun k => Gacs.Strong.runs_exists Gacs.Strong.line (R.slice (fine k)).toLib a
  have zero : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b
  exact tendsto_nhds_unique (h.2 I y δ fine μ zero run) (h'.2 I y δ fine μ zero run)

end
end Memory
