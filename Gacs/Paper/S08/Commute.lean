module

public import Gacs.Paper.S08.Soldiers

/-! The commutativity argument of Theorem 8.1. Use the odd
modulus permitted by its existential conclusion to rule out the
half-period tie of (8.5), reported on the board in #4025. -/

@[expose] public section

namespace Gacs.Paper.Eight

open scoped Classical
noncomputable section

variable {S : Type} {U : ℕ} {Tr : Transition S} {ξ : Config ℤ (Cell S U)} {x y z : ℤ}

def linked (y z : ℤ) := z = y-1 ∨ z = y+1

/-- The two-neighbor relation on the line is symmetric. -/
theorem linked_symm (h : linked y z) : linked z y := by unfold linked at *; omega

/-- A free site has no lagging neighbor. -/
theorem neighbor_ready (size : 2 < U) (f : y ∈ free (march Tr U) ξ) (a : linked y z) :
    ahead (ξ y) (ξ z) := by
  have h := (free_iff Tr size _ _).mp f
  rcases a with rfl | rfl
  · exact h.1
  · exact h.2

/-- With odd modulus adjacent free sites have equal ages, as
used in the penultimate paragraph of the proof on p. 78. -/
theorem aligned (size : 2 < U) (odd : Odd U)
    (fx : x ∈ free (march Tr U) ξ) (fy : y ∈ free (march Tr U) ξ)
    (a : linked y x) : Age (ξ x) = Age (ξ y) :=
  mutual_ages odd (neighbor_ready size fy a) (neighbor_ready size fx (linked_symm a))

/-- If a free site is updated first, any other free site still
sees the same input and a non-lagging neighbor on this side.
When it is the updated neighbor, its Prev now stores the old Cur. -/
theorem input_stable (size : 2 < U) (odd : Odd U)
    (fx : x ∈ free (march Tr U) ξ) (fy : y ∈ free (march Tr U) ξ)
    (a : linked y z) :
    ahead (ξ y) (step (march Tr U) ξ {x} z) ∧
    view (ξ y) (step (march Tr U) ξ {x} z) = view (ξ y) (ξ z) := by
  by_cases e : z = x
  · subst z
    have same := aligned size odd fx fy a
    rw [chosen,free_advance Tr size fx]
    have E : Age (advance Tr (ξ (x-1)) (ξ x) (ξ (x+1))) = Age (ξ y) + 1 := by
      change Age (ξ x) + 1 = _
      rw [same]
    constructor
    · rw [ahead,E,add_sub_cancel_left,amod_one size]
      exact zero_le_one
    · rw [view,view,E,ite_eq_right (advance_ne size _),ite_eq_left same]
      rfl
  · rw [other _ _ e]
    exact ⟨neighbor_ready size fy a,rfl⟩

/-- The full transition at y is unchanged if a distinct free
cell updates first. -/
theorem march_preserved (size : 2 < U) (odd : Odd U)
    (fx : x ∈ free (march Tr U) ξ) (fy : y ∈ free (march Tr U) ξ) (e : x ≠ y) :
    nextRow (march Tr U) (step (march Tr U) ξ {x}) y = nextRow (march Tr U) ξ y := by
  obtain ⟨l,le⟩ := input_stable size odd fx fy (z := y-1) (Or.inl rfl)
  obtain ⟨r,re⟩ := input_stable size odd fx fy (z := y+1) (Or.inr rfl)
  rw [free_advance Tr size fy]
  simp only [nextRow,triple,march,other _ _ e.symm,allowed,ite_eq_left (And.intro l r)]
  unfold advance
  rw [le,re]

/-- Gács’s advertised rule commutes on every configuration
for each odd modulus larger than two. -/
theorem march_commutes (Tr : Transition S) (size : 2 < U) (odd : Odd U) :
    commutative (march Tr U) :=
  commute_of_preserved fun _ _ fx _ fy e => march_preserved size odd fx fy e

end
end Gacs.Paper.Eight
