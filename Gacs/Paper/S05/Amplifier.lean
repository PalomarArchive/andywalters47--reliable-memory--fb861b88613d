module

public import Gacs.Paper.S05.Specification

/-! Gács §§5.2–5.3, pp. 45–46. These are the properties
to be proved for the later construction. They are kept
separate from its existence. Levels start at zero in Lean. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word read)
noncomputable section

structure Amplifier (cap : ℕ → ℕ) where
  M : ∀ k, Medium (Letters cap k)
  Φ : ∀ k, Maps (Letters cap k) (Letters cap (k+1))
  sim : ∀ k, Simulates (M k) (M (k+1)) (Φ k)

variable {cap : ℕ → ℕ} {H : Hierarchy (Letters cap)}
    (A : Amplifier cap) (C : CodeComplex H 2) (ρ : ℤ → Word 2)
    (D : ℕ → Time) (ε δ : ℕ → ℝ)

def vacancies (k : ℕ) := (A.M k).vacancy

def prepared := preparedRows H (vacancies A) (selectedStates C ρ)

def trickleDown := ∀ k, trickles (A.M k) (A.M (k+1)) (A.Φ k) (H.φ k)
    (read (C.F k)) (read (C.F (k+1))) (fieldSpec H k)
    (D k) (D (k+1)) (δ k)

def initiallyStableAll := ∀ k, initiallyStable (A.M k) (prepared A C ρ k) (ε k) (2*D k)

def small (b : ℕ → ℝ) := (∀ k, 0 < b k) ∧ Summable b ∧ (∑' k, b k) < 1/6

/-- The initial-row obligations in 5.12(c). These are
properties of the specific configurations constructed in
Definition 5.8. -/
structure Coded : Prop where
  unit : (A.M 0).size = 1
  valid : ∀ k, prepared A C ρ k ∈ (A.M k).configs
  live : full (vacancies A) (limitRow H (selectedStates C ρ))
  encoded : ∀ k, (A.Φ k).encode (prepared A C ρ (k+1)) = prepared A C ρ k

/-- Hypotheses for the finite probability calculation (5.10).
An unbounded scale sequence and a linear-in-noise bound on
the sum are separate requirements when invoking it. -/
structure StableInput : Prop extends Coded A C ρ where
  monotone : Monotone D
  costs : ∀ k, ε k < δ k
  first : small ε
  total : small δ
  trickle : trickleDown A C D δ
  stable : initiallyStableAll A C ρ D ε

variable {A C ρ D ε δ}

/-- Body sizes from the simulation agree with the products
of arities specified in 5.5. -/
theorem amplifier_sizes (u : (A.M 0).size = 1) (tr : trickleDown A C D δ)
    (k : ℕ) : (A.M k).size = size H k := by
  induction k with
  | zero => exact u
  | succ k ih => rw [(tr k).2.2.1,ih,size]

/-- A direct way to establish the encoded-input condition
for the canonical encoder, from validity and local occupancy
checks. -/
theorem coded_of_encoder (u : (A.M 0).size = 1)
    (valid : ∀ k, prepared A C ρ k ∈ (A.M k).configs)
    (live : ∀ k, occupied (vacancies A k) (selectedStates C ρ k))
    (children : preservesCells H (vacancies A))
    (enc : ∀ k, (A.Φ k).encode = encoder H (vacancies A) k) :
    Coded A C ρ := by
  have fit := selected_fitted C ρ
  refine ⟨u,valid,full_limit fit live children,fun k => ?_⟩
  rw [enc]
  exact (proposition57 fit live children k).1

/-- The input conditions give occupied cells covering the
entire line at every level, with the correct physical sizes. -/
theorem prepared_covers (I : Coded A C ρ) (tr : trickleDown A C D δ) (k : ℕ) :
    coversLine (A.M k).vacancy (A.M k).size (prepared A C ρ k) := by
  rw [amplifier_sizes I.unit tr]
  exact expand_covers H I.live k

/-- At every chosen base its initial symbol is occupied
and its field is exactly the prescribed substring. -/
theorem prepared_value (I : Coded A C ρ) (k : ℕ) (z : ℤ) :
    occupied (A.M k).vacancy (prepared A C ρ k (place H k z)) ∧
    read (C.F k) (prepared A C ρ k (place H k z)) = payload H ρ k z := by
  unfold prepared preparedRows
  rw [expand_place]
  exact ⟨I.live k z,limit_field C ρ k z⟩

end
end Gacs.Paper
