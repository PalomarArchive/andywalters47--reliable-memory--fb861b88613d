module

public import Gacs.Paper.S05.Estimate

/-! Gács §5.3, p. 46. Consequences of (5.10) for an
amplifier on the infinite line. We expose the unbounded
time requirement and the actual sum of the errors. -/

@[expose] public section

namespace Gacs.Paper
open MeasureTheory
open Gacs.Strong (Word read)
noncomputable section

variable {cap : ℕ → ℕ} {H : Hierarchy (Letters cap)}
    {A : Amplifier cap} {C : CodeComplex H 2} {ρ : ℤ → Word 2}
    {D : ℕ → Time} {ε δ : ℕ → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {t : Time}

def unbounded (D : ℕ → Time) := ∀ t, ∃ n, t < D n

def readError (C : CodeComplex H 2) (ρ : ℤ → Word 2)
    (η : RandomHistory Ω ℤ (Letters cap 0)) (x : ℤ) (t : Time) :=
  {ω | read (C.F 0) (η.path ω x t) ≠ ρ x}

/-- A wrong read at the query time implies failure of the
finite intersection, regardless of its chosen height. -/
theorem read_failure (I : StableInput A C ρ D ε δ)
    (η : RandomHistory Ω ℤ (Letters cap 0)) (x : ℤ) (t : Time) (n : ℕ) :
    readError C ρ η x t ⊆ failure A C ρ D n 0 x t η.path := by
  intro ω err good
  have h := (through_first good t (at_center (I.trickle 0).1 t)).2
  rw [payload_bottom,show place H 0 x = x by simp [place,anchor,size]] at h
  exact err h

/-- The upper bound in (5.10) at level one is at most
the sum of all trickle-down costs, since εₙ < ε″ₙ. -/
theorem estimate_total (less : ∀ k, ε k < δ k) (s : small δ) (n : ℕ) :
    ε n + ∑ j ∈ Finset.range n, δ j ≤ ∑' j, δ j := by
  have a := s.2.1.sum_le_tsum (Finset.range (n+1)) fun i _ => (s.1 i).le
  rw [Finset.sum_range_succ,add_comm] at a
  exact (add_le_add_left (less n).le _).trans a

/-- Every fully specified input, every site, every time.
This uniform bound follows from (5.10) once some level's
radius reaches the time of the query. -/
theorem storage (I : StableInput A C ρ D ε δ) (clear : specifiedInput ρ)
    (grow : unbounded D) (η : RandomHistory Ω ℤ (Letters cap 0)) (f : Filtration η.path)
    (ok : (A.M 0).trajectories η f) (init : starts η (prepared A C ρ 0))
    (x : ℤ) (t : Time) : η.law.real (readError C ρ η x t) < ∑' j, δ j := by
  let _ : IsProbabilityMeasure η.law := η.prob
  obtain ⟨n,reach⟩ := grow t
  have e := estimate510 (t := t) I clear η f ok init x n (by simpa using reach)
  simp only [zero_add] at e
  exact (measureReal_mono (read_failure I η x t n)).trans_lt
    (e.trans_le (estimate_total I.costs I.total n))

/-- In particular the advertised total below one sixth
gives a uniform bit error below one sixth. -/
theorem below_sixth (I : StableInput A C ρ D ε δ) (clear : specifiedInput ρ)
    (grow : unbounded D) (η : RandomHistory Ω ℤ (Letters cap 0)) (f : Filtration η.path)
    (ok : (A.M 0).trajectories η f) (init : starts η (prepared A C ρ 0))
    (x : ℤ) (t : Time) : η.law.real (readError C ρ η x t) < 1/6 :=
  (storage I clear grow η f ok init x t).trans I.total.2.2

end
end Gacs.Paper
