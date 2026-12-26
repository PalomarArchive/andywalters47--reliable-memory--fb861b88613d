module

public import Gacs.Paper.Gap15.Announced

/-! G, §§15.12 and 15.16. Trace a break in the 14.22 count to one of the physical loss mechanisms. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x : ℤ} {i z r : Time} {d : DieTable A}

/-- If the announcement bit was low at a reading of a live
neighbor, that neighbor survives the two subsequent upper
dwells, apart from the Finish exception. This uses all the
possible subclocks, including cancelled ones. -/
theorem Timed.survive (h : Timed d) (g : Ground A) (lag : r ≤ i+2*A.M.P.upper)
    (ratio : A.M.P.upper ≤ 2*A.M.P.lower) (tests : checkedSwitches A x i r)
    (cut : ∀ u ∈ Set.Icc i r, ¬terminal (A.F (A.h x u)))
    (l : (A.F (A.h x i)).kind.live) (off : (A.F (A.h x i)).dying.self = false) :
    ∀ u ∈ Set.Icc i r, (A.F (A.h x u)).kind.live := by
  have c := h.fresh l off
  intro v b
  rcases b.1.eq_or_lt with e|e
  · exact e ▸ l
  rcases le_or_gt v (i+2*A.M.P.lower) with a|a
  · have p₀ := h.pair (k := 2) g a
      (fun t j => tests _ ⟨j.1,j.2.trans b.2⟩)
      (fun t j => cut _ ⟨j.1,j.2.trans b.2⟩) le_rfl c e
    exact (p₀ _ ⟨e.le,le_rfl⟩).1
  have y : i < i+2*A.M.P.lower :=
    lt_add_of_pos_right _ (mul_pos (by norm_num) A.M.P.pos)
  have old := h.pair (k := 2) g le_rfl
    (fun t j => tests _ ⟨j.1,j.2.trans (a.le.trans b.2)⟩)
    (fun t j => cut _ ⟨j.1,j.2.trans (a.le.trans b.2)⟩) le_rfl c y
  have z₀ : v ≤ i + 2*A.M.P.lower + 2*A.M.P.lower := by
    rw [add_assoc,←two_mul]
    exact b.2.trans (lag.trans (by gcongr))
  have end' := h.pair (k := 0) g z₀
    (fun t j => tests _ ⟨y.trans j.1,j.2.trans b.2⟩)
    (fun t j => cut _ ⟨y.le.trans j.1,j.2.trans b.2⟩) (by decide)
    (old _ ⟨y.le,le_rfl⟩) a
  exact (end' _ ⟨a.le,le_rfl⟩).1

/-- Precise residual risks at an actual pair loss. The last
case is a loss of the sibling relation despite continuous life,
where §14.19 and the age and color rules have to be used, or a neighbor
that has announced its death by the later read. -/
def interruption (A : Scene s S D) (x : ℤ) (i r : Time) (j : Bool) :=
  shadow A x j r ∨ (A.F (A.h (near A x j) i)).dying.self = true ∨
    (∃ t ∈ Set.Icc i r, terminal (A.F (A.h (near A x j) t))) ∨
    ((∀ t ∈ Set.Icc i r, (atCell A ⟨near A x j,t⟩).kind.live) ∧ ¬neighborsAt A x j r) ∨
    (A.F (A.h (near A x j) r)).dying.self = true

/-- A candid ledger of the remaining ways to fund a new
unmarked grant after a reset. A delayed Die that starts only
after the clearing read is no longer one of them. -/
theorem Reopen.obstacle (h : Reopen p x i z r)
    (k : (atCell A ⟨x,i⟩).kind = .member)
    (l : 0 < addrAt A ⟨x,i⟩) (e : addrAt A ⟨x,i⟩+1 < s.Q)
    (g : Ground A) (timed : Timed d) (ratio : A.M.P.upper ≤ 2*A.M.P.lower)
    (tests : ∀ j, checkedSwitches A (near A x j) i r) :
    ∃ j, neighborsAt A x j i ∧ loadAt p ⟨near A x j,i⟩ ≤ loadAt p ⟨x,i⟩ ∧
      (interruption A x i r j ∨ loadAt p ⟨x,r⟩ = 0) := by
  obtain ⟨j,a,b,c⟩ := h.loss k l e g
  refine ⟨j,a,b,?_⟩
  by_cases zero : loadAt p ⟨x,r⟩ = 0
  · exact .inr zero
  left
  rcases c with f|f|f
  · exact Or.inl f
  swap
  · exact Or.inr (Or.inr (Or.inr (Or.inr (f.resolve_right zero))))
  right
  by_cases w : (A.F (A.h (near A x j) i)).dying.self = true
  · exact Or.inl w
  right
  by_cases y : ∃ t ∈ Set.Icc i r, terminal (A.F (A.h (near A x j) t))
  · exact Or.inl y
  push Not at y
  exact Or.inr (Or.inl ⟨timed.survive g h.close.le ratio (tests j) y a.2.1
    (Bool.eq_false_iff.mpr w),f⟩)

end
end Gacs.Paper.Gap15
