module

public import Paper.Statements
public import Gacs.Theorem31
public import Gacs.Paper.S06.Homogeneous
public import Paper.PrintedRing

/-! # The results of the paper

Each statement of `Paper/Statements.lean` is proved here from the library. The definitions there are written again from
Mathlib only, so this file also shows that they are the ones of the library: both statements are equivalences. -/

@[expose] public section

namespace Memory
open MeasureTheory
noncomputable section

section translate
variable {q d : ℕ}

def Matrix.toLib (P : Matrix q) : Gacs.Strong.Table q := ⟨P.prob,P.range,P.total⟩
def Matrix.ofLib (P : Gacs.Strong.Table q) : Matrix q := ⟨P.entry,P.range,P.total⟩
def Field.toLib (F : Field q d) : Gacs.Strong.Field q d := ⟨F.nonempty,F.pos,F.ordered⟩
def Field.ofLib (F : Gacs.Strong.Field q d) : Field q d := ⟨F.nonempty,F.pos,F.ordered⟩

theorem trajectory_iff {X : Type} (v : Neighbours X) (Q : Matrix q) (a : State q) (μ : Measure (History X q)) :
    Trajectory v Q a μ ↔ Gacs.Strong.Runs v Q.toLib a μ := Iff.rfl

theorem noisy_iff {X : Type} (v : Neighbours X) (P : Matrix q) (a : State q) (ε : ℝ) (μ : Measure (History X q)) :
    Noisy v P a ε μ ↔ Gacs.Strong.Rectangles v P.toLib a ε μ := Iff.rfl

theorem remembers_iff (P : Matrix q) (F : Field q d) (c : ℝ) :
    Remembers P F c ↔ Gacs.Strong.Wider Gacs.Strong.line P.toLib F.toLib c := Iff.rfl

theorem everywhere_iff (P : Matrix q) (F : Field q d) (c : ℝ) :
    RemembersEverywhere P F c ↔ Gacs.Strong.Full.RemembersAll P.toLib F.toLib c := Iff.rfl

theorem matrix_iff (P : Matrix q) (F : Field q d) (c : ℝ) :
    RemembersMatrix P F c ↔ Gacs.Strong.Remembers Gacs.Strong.line P.toLib F.toLib c := by
  constructor
  · rintro ⟨C,δ,a,b,e,h⟩
    exact ⟨C,δ,a,b,e,fun s => (h s).imp fun _ k => ⟨k.1,fun ε l r Q n => k.2 ε l r (.ofLib Q) n⟩⟩
  · rintro ⟨C,δ,a,b,e,h⟩
    exact ⟨C,δ,a,b,e,fun s => (h s).imp fun _ k => ⟨k.1,fun ε l r Q n => k.2 ε l r Q.toLib n⟩⟩
end translate

/-- Theorem B is the statement `FullTarget` of the library. -/
theorem theoremB_iff : TheoremB ↔ Gacs.Strong.Full.FullTarget := by
  constructor
  · intro h c hc
    obtain ⟨q,d,P,F,k⟩ := h c hc
    exact ⟨q,d,P.toLib,F.toLib,k⟩
  · intro h c hc
    obtain ⟨q,d,P,F,k⟩ := h c hc
    exact ⟨q,d,.ofLib P,.ofLib F,k⟩

/-- **Theorem B.** -/
theorem theoremB : TheoremB := theoremB_iff.mpr Gacs.theorem31_with_rings

/-- One matrix has all the properties: noisy histories on the line, perturbed matrices on the line, and large rings. -/
theorem one_matrix (c : ℝ) (hc : 1 < c) : ∃ (q d : ℕ) (P : Matrix q) (F : Field q d),
    Remembers P F c ∧ RemembersMatrix P F c ∧ RemembersEverywhere P F c := by
  obtain ⟨q,d,P,F,k⟩ := theoremB c hc
  have w : Remembers P F c := by
    obtain ⟨C,δ,_,_,hC,hδ,h1,_,_,spec⟩ := k
    refine ⟨C,δ,hC,hδ,h1,fun s => ?_⟩
    obtain ⟨a,start,ok⟩ := spec s
    exact ⟨a,start,fun ε l r => (ok ε l r).1⟩
  exact ⟨q,d,P,F,w,(matrix_iff P F c).mpr (Gacs.Strong.wider_suffices ((remembers_iff P F c).mp w)),k⟩

/-- **Theorem A.** -/
theorem theoremA : TheoremA := fun c hc => by
  obtain ⟨q,d,P,F,w,m,_⟩ := one_matrix c hc
  exact ⟨q,d,P,F,w,m⟩

/-- Noisy histories exist, on the line and on every ring: the hypothesis of the theorems is never empty. -/
theorem noisy_exist {X : Type} [Countable X] {q : ℕ} (v : Neighbours X) (P : Matrix q) (a : State q) (ε : ℝ) (h : 0 ≤ ε) :
    ∃ μ, Noisy v P a ε μ := Gacs.Strong.rectangles_exist v P.toLib a ε h

/-- The sentence on finite space needs the time as a factor: without it no matrix and no field satisfy the bound. -/
theorem printedRing_needs_time {q d : ℕ} (P : Matrix q) (F : Field q d) : ¬PrintedRing P F := by
  rintro ⟨C,δ,c₂,N₀,a,b,h⟩
  exact Gacs.Strong.Full.printed_ring_false P.toLib F.toLib
    ⟨C,δ,c₂,N₀,a,b,fun s => (h s).imp fun _ k => ⟨k.1,fun ε l r N m Q n => k.2 ε l r N m (.ofLib Q) n⟩⟩

end
end Memory

namespace Mathathon.P18
open MeasureTheory

/-- **Corollary C.** The conclusion is Problem 18 of the Mathathon, with the name, the definitions and the statement of its official file. -/
theorem exists_positiveRates_two_invariant_measures :
    ∃ (k : ℕ) (T : LocalRule k), PositiveRates T ∧
      ∃ μ ν : Measure (ℤ → Fin k), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        (transitionKernel T).Invariant μ ∧ (transitionKernel T).Invariant ν ∧ μ ≠ ν :=
  Gacs.Paper.P18.of_target Gacs.theorem31

end Mathathon.P18
