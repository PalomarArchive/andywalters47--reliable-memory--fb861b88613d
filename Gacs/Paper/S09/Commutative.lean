module

public import Gacs.Paper.S09.Standard

/-! The commutativity needed in §19.1 for the standard version
of the §8 transition. Frozen cells can never be one of the two
competing effective updates. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Eight
variable {M : Computer} {ξ : Config ℤ (Full M.work)} {x y z : ℤ}

/-- Free sites see each active neighbor at an admissible age. -/
theorem waiting (f : y ∈ free (marching M) ξ) (a : linked y z) :
    waitsFor (ξ y) (ξ z) := by
  have h := (may_iff M _ _).mp f
  rcases a with rfl | rfl
  · exact h.2.1
  · exact h.2.2

/-- Two free neighbors are active with equal Ages. -/
theorem together (fx : x ∈ free (marching M) ξ) (fy : y ∈ free (marching M) ξ)
    (a : linked y x) : Age (fields (ξ x)) = Age (fields (ξ y)) :=
  mutual_ages ⟨1,rfl⟩ (waiting fy a ((may_iff M _ _).mp fx).1)
    (waiting fx (linked_symm a) ((may_iff M _ _).mp fy).1)

/-- When a free neighbor has already updated, the waiting
cell reads its old state via Prev. In all cases the input is
the same and the pending step remains allowed. -/
theorem preserved_view (fx : x ∈ free (marching M) ξ) (fy : y ∈ free (marching M) ξ)
    (a : linked y z) :
    waitsFor (ξ y) (step (marching M) ξ {x} z) ∧
    sees (ξ y) (step (marching M) ξ {x} z) = sees (ξ y) (ξ z) := by
  by_cases e : z = x
  · subst z
    let s := action M (ξ (x-1)) (ξ x) (ξ (x+1))
    have h := (may_iff M _ _).mp fx
    have eq : step (marching M) ξ {x} x = combined s :=
      (chosen _ _ x).trans (ite_eq_left h)
    have age := together fx fy a
    have d : Age s = Age (fields (ξ y)) + 1 := by
      change Age (fields (ξ x)) + 1 = _
      rw [age]
    have awake : working (combined s) := still_working M h.1
    rw [eq]
    constructor
    · intro _
      rw [ahead,combined_fields,d,add_sub_cancel_left,amod_one (by decide : 2 < 3)]
      exact zero_le_one
    · rw [sees,sees,ite_eq_left awake,ite_eq_left h.1,combined_fields,view,view,
        d,ite_eq_right (advance_ne (by decide : 2 < 3) _),ite_eq_left age]
      rfl
  · rw [other _ _ e]
    exact ⟨waiting fy a,rfl⟩

/-- A distinct effective update leaves the entire pending
standard computer step unchanged, including its stored history. -/
theorem preserved_action (fx : x ∈ free (marching M) ξ) (fy : y ∈ free (marching M) ξ)
    (ne : x ≠ y) :
    nextRow (marching M) (step (marching M) ξ {x}) y = nextRow (marching M) ξ y := by
  have h := (may_iff M _ _).mp fy
  obtain ⟨l,le⟩ := preserved_view fx fy (z := y-1) (Or.inl rfl)
  obtain ⟨r,re⟩ := preserved_view fx fy (z := y+1) (Or.inr rfl)
  have can : may (step (marching M) ξ {x} (y-1)) (ξ y)
      (step (marching M) ξ {x} (y+1)) := ⟨h.1,l,r⟩
  simp only [nextRow,triple,marching,other _ _ ne.symm,ite_eq_left can]
  refine Eq.trans ?_ (ite_eq_left h).symm
  unfold action
  rw [le,re]

/-- Definition 9.3's commutativity requirement holds on
every row of the enlarged standard alphabet. -/
theorem computer_commutes (M : Computer) : commutative (computer M).Tr :=
  commute_of_preserved fun _ _ fx _ fy e => preserved_action (M := M) fx fy e

end
end Gacs.Paper.Nine
