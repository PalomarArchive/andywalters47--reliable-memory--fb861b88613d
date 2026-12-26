module

public import Gacs.Paper.S02.Perturb
public import Gacs.Strong.Gap

/-! Gács, math/0003117v2, §3.1 pp. 20–21. Connect the reviewed
discrete assertion to (3.1) on the canonical history space.
Use fixed input letters, uniform constants, entrywise matrix
perturbations and the infinite line as specified in Strong.Target. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word Path Field Table read Near line Runs)
open MeasureTheory
noncomputable section

variable {q d : ℕ} {c : ℝ} {P : Table q} {F : Field q d}

def homogeneous (a : Word q) (h : History ℤ (Word q)) := ∀ x, h x 0 = a

def stores (P : Table q) (F : Field q d) (c : ℝ) :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ s : Word d, ∃ a : Word q, read F a = s ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ Q : Table q, Near P Q ε →
        ∀ μ : Measure (Path ℤ q), ∀ [IsProbabilityMeasure μ],
          (∀ᵐ w ∂μ, homogeneous a (hold w)) →
          PCA Q (canonical μ) (natural ℤ q) →
          ∀ x : ℤ, ∀ n : ℕ, 0 < n →
          μ.real {w | read F (hold w x n) ≠ s} < (n : ℝ)^(-c) + C*ε

/-- Repeating one symbol gives exactly the homogeneous start
in Definition 3.1, with site-independent choice of symbol. -/
theorem homogeneous_iff (a : Word q) (w : Path ℤ q) :
    homogeneous a (hold w) ↔ w 0 = fun _ => a := by
  simp only [homogeneous,hold,Nat.floor_zero,funext_iff]

/-- In the selected matrix convention the target's memory
clause is equivalent to (3.1) in real-time history notation.
Existence for every table follows from the probability theorem. -/
theorem stores_iff :
    stores P F c ↔ Strong.Remembers line P F c := by
  constructor
  · rintro ⟨C,δ,u,v,b,spec⟩
    refine ⟨C,δ,u,v,b,fun s => ?_⟩
    obtain ⟨a,start,ok⟩ := spec s
    refine ⟨a,start,fun ε l r Q close => ⟨Strong.runs_exists line Q a,?_⟩⟩
    intro μ runs x n positive
    let _ := runs.1
    obtain ⟨e,pca⟩ := pca_iff.mp runs
    have h := ok ε l r Q close μ (e.mono fun w hw => (homogeneous_iff a w).mpr hw)
      pca x n positive
    simpa only [hold,Nat.floor_natCast] using h
  · rintro ⟨C,δ,u,v,b,spec⟩
    refine ⟨C,δ,u,v,b,fun s => ?_⟩
    obtain ⟨a,start,ok⟩ := spec s
    refine ⟨a,start,?_⟩
    intro ε l r Q close μ _ h law x n positive
    have runs : Runs line Q a μ := pca_iff.mpr
      ⟨h.mono fun w v => (homogeneous_iff a w).mp v,law⟩
    simpa only [hold,Nat.floor_natCast] using (ok ε l r Q close).2 μ runs x n positive

/-- The infinite discrete theorem for all requested exponents
can equivalently be proved directly in the paper notation
above. Neither side is asserted here. -/
theorem target_iff : Strong.Target ↔
    ∀ c : ℝ, 1 < c → ∃ q d, ∃ (P : Table q) (F : Field q d), stores P F c := by
  simp only [Strong.Target,stores_iff]

end
end Gacs.Paper
