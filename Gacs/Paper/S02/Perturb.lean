module

public import Gacs.Paper.S02.Rates
public import Gacs.Strong.SpaceTime

/-! Gács, math/0003117v2, §2.5, Definition 2.19, p. 19.
The deterministic perturbation is a constraint on a class
of processes, with no requirement that a process be Markov.
This is distinct from changing entries in a fixed matrix. -/

@[expose] public section

namespace Gacs.Paper
open MeasureTheory
open Gacs.Strong (Word Path Table line localRow)
noncomputable section

variable {Ω X S : Type} [MeasurableSpace Ω] {q : ℕ}

def damaged [Add X] [Sub X] [One X] (Tr : Transition S) (h : History X S)
    (n : ℕ) (x : X) := h x (n+1) ≠ intended Tr h x (n+1)

structure Perturb [MeasurableSpace S] [Add X] [Sub X] [One X] (Tr : Transition S)
    (ε : ℝ) (η : RandomHistory Ω X S) (A : Filtration η.path) : Prop where
  held : ∀ ω, discrete (η.path ω)
  simultaneous : ∀ (n : ℕ) (I : Finset X) E, MeasurableSet[A.know n] E →
    η.law.real (E ∩ {ω | ∀ x ∈ I, damaged Tr (η.path ω) n x}) ≤
      η.law.real E * ε ^ I.card

variable {Tr : Transition (Word q)} {P : Table q}
  {μ : Measure (Path ℤ q)} {a : Word q} {ε : ℝ}

/-- For a held path the intended state at positive integer
date n+1 uses the three actual predecessor symbols at date n. -/
theorem intended_line (w : Path ℤ q) (x : ℤ) (n : ℕ) :
    intended Tr (hold w) x (n+1) = Tr (localRow line w n x) := by
  simp only [intended,add_tsub_cancel_right,triple,atTime,hold,Nat.floor_natCast]
  rfl

/-- A simultaneous displacement event is exactly the
next-row error event of the existing probability library. -/
theorem damage_eq (n : ℕ) (I : Finset ℤ) :
    {w : Path ℤ q | ∀ x ∈ I, damaged Tr (hold w) n x} = Strong.errors line Tr n I := by
  ext w
  simp only [Set.mem_ofPred_eq,damaged,intended_line,Strong.errors,Strong.fault]
  simp only [hold,Nat.floor_add_one (zero_le : (0 : Time) ≤ n),Nat.floor_natCast]

/-- On the canonical discrete probability space, adding a
specified constant row to Definition 2.19 yields exactly the
library's simultaneous-error contract. -/
theorem perturb_iff [IsProbabilityMeasure μ] :
    Strong.Perturbed line Tr a ε μ ↔ (∀ᵐ w ∂μ, w 0 = fun _ => a) ∧
      Perturb Tr ε (canonical μ) (natural ℤ q) := by
  constructor
  · intro h
    refine ⟨h.2.1,fun w => held_discrete w,?_⟩
    intro n I E v
    change μ.real (E ∩ {w | ∀ x ∈ I, damaged Tr (hold w) n x}) ≤ _
    rw [damage_eq]
    exact h.2.2 n I E ((past_iff _ _).mp v)
  · rintro ⟨start,r⟩
    refine ⟨inferInstance,start,?_⟩
    intro n I H h
    rw [← damage_eq]
    exact r.simultaneous n I H ((past_iff _ _).mpr h)

/-- Correct-symbol probability at least 1−ε on every input
is equivalent to entrywise closeness to a deterministic table. -/
theorem near_iff :
    Strong.Near (Strong.deterministic Tr) P ε ↔ ∀ r, 1-ε ≤ P.entry r (Tr r) := by
  constructor
  · intro e r
    have h := (abs_le.mp (e r (Tr r))).1
    simp only [Strong.deterministic,ite_true] at h
    linarith
  intro e r s
  have h := e r
  have b := (P.range r (Tr r)).2
  by_cases eq : s = Tr r
  · subst s
    simp only [Strong.deterministic,ite_true,abs_le]
    constructor <;> linarith
  · have sum : P.entry r s + P.entry r (Tr r) ≤ 1 := by
      have m := (Strong.mass_range P r {s,Tr r}).2
      simpa [Strong.mass,eq] using m
    simp only [Strong.deterministic,ite_eq_right eq,sub_zero,abs_of_nonneg (P.range r s).1]
    linarith

/-- As asserted after Definition 2.19, a probabilistic
automaton whose prescribed output has probability at least
1−ε always gives a permitted deterministic perturbation. -/
theorem pca_perturbs [IsProbabilityMeasure μ] (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (a0 : ∀ᵐ w ∂μ, w 0 = fun _ => a) (law : PCA P (canonical μ) (natural ℤ q))
    (ok : ∀ r, 1-ε ≤ P.entry r (Tr r)) :
    Perturb Tr ε (canonical μ) (natural ℤ q) :=
  ((perturb_iff (a := a)).mp (Strong.errors_of_rectangles
    (Strong.deterministic_near (pca_iff.mpr ⟨a0,law⟩) (near_iff.mpr ok) h0) h1)).2

end
end Gacs.Paper
