module

public import Gacs.Paper.S21.Color

/-! Consumer B. Definition 21.13 and
the infinite-line specialization of Lemma
21.14. The one-step implication will
require joint estimates for arbitrary
finite separated families in C. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Image b) (n : ℕ)

def apart (f : Layout) (n : ℕ) (I : Finset ℤ) :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → 3*C₁*(B f.R n:ℤ) ≤ |x-y|

def poor (x : ℤ) : Set (Sample b) :=
  {w | ¬whole u w m.msg n (start b.plan n) x}

def noGood (I : Finset ℤ) : Set (Sample b) :=
  {w | ∀ x ∈ I, w ∈ poor m u n x}

def probabilistic :=
  ∀ I, apart b.plan n I → m.μ.real (noGood m u n I) ≤
    Adaptive.sigma (rate c b.plan) (n+1) ^ I.card

def SelfOrganization :=
  ∀ j, probabilistic m u j → probabilistic m u (j+1)

/-- The uniform latent initial row
establishes the full product assertion
at the first level, even for sets with
no imposed distance condition. -/
theorem initial_probability : probabilistic m u 0 := by
  intro I _
  rcases I.eq_empty_or_nonempty with h|⟨i,j⟩
  · simp [h,noGood]
  have h := ae_iff.mp m.runs.2.1
  have k : m.μ (noGood m u 0 I) = 0 := by
    apply measure_mono_null _ h
    intro w z e
    apply z i j
    simpa only [start,rise,Finset.range_zero,Finset.sum_empty,mul_zero,Nat.cast_zero]
      using initial_blue u e i
  rw [Measure.real,k,ENNReal.toReal_zero]
  unfold Adaptive.sigma
  positivity

/-- Applying the one-step result only
at the successive starting dates gives
the whole-line claim at every level. -/
theorem propagated (h : SelfOrganization m u) : probabilistic m u n := by
  induction n with
  | zero => exact initial_probability m u
  | succ j ih => exact h j ih

/-- A single bad interval costs at
most the level's tolerance for every
integer translate. -/
theorem one_strip (h : probabilistic m u n) (a : ℤ) :
    m.μ.real (poor m u n a) ≤ Adaptive.sigma (rate c b.plan) (n+1) := by
  simpa [noGood] using h {a} (by simp [apart])

/-- The starting date increments are
exactly the C₂ periods of Lemma 21.14. -/
theorem start_next (f : Layout) :
    start f (n+1) = start f n + C₂*upper f.R (n+1) := by
  rw [start,rise_succ,mul_add,start]

end
end Gacs.Paper.SelfOrg
