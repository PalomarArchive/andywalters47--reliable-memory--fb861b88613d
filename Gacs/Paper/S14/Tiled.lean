module

public import Gacs.Paper.S14.Sync

/-! A full line of consecutive colonies at a common age.
Use the actual oriented order (13.2), legal member
addresses, and the first color convention. Index z
counts bodies of width B. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} (a : Age s) (n : ℕ) (z : ℤ)

def residueAt (s : Level) (z : ℤ) := z % (s.Q:ℤ)

def localCoord (s : Level) (z : ℤ) := residueAt s z - center s

def tile : Cell s :=
  {icy s n (localCoord s z) with age := a}

def tiled : Input (Cell s) :=
  ⟨tile a n z,fun j => tile a n (z+sign j),fun _ => true⟩

/-- Every body has a legal member address given
by Euclidean residue, even at negative sites. -/
theorem tile_data :
    (tile a n z).addr.val = residueAt s z ∧
    (tile a n z).age = a ∧ valid (tile a n z) ∧
    innerAddr s (residueAt s z) := by
  have p := (stages s).1
  have i : innerAddr s (residueAt s z) :=
    ⟨Int.emod_nonneg _ (by omega : (s.Q:ℤ) ≠ 0),Int.emod_lt_of_pos _ (by omega)⟩
  have e : center s+localCoord s z = residueAt s z := by unfold localCoord; ring
  have m : center s+localCoord s z ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)) := by
    rw [e,Set.mem_Ico]; unfold innerAddr at i; omega
  have v : (tile a n z).addr.val = residueAt s z := by
    simp only [tile,icy,icyAddr,dite_eq_left m]
    exact e
  refine ⟨v,rfl,⟨?_,fun _ _ => rfl⟩,i⟩
  change innerAddr s (tile a n z).addr.val
  rwa [v]

/-- In the indicated direction the next residue
increments or decrements by one exactly off the
colony end. At that end the next residue wraps. -/
theorem tile_step (j : Bool) :
    residueAt s (z+sign j) =
      if residueAt s z = endAddr s j then endAddr s (!j) else residueAt s z + sign j := by
  have p := (stages s).1
  have i : innerAddr s (residueAt s z) :=
    ⟨Int.emod_nonneg _ (by omega : (s.Q:ℤ) ≠ 0),Int.emod_lt_of_pos _ (by omega)⟩
  have m : residueAt s (z+sign j) = (residueAt s z + sign j) % (s.Q:ℤ) := by
    simp only [residueAt,Int.emod_add_emod]
  rw [m]
  cases j
  · simp only [endAddr,sign,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
    split
    · rename_i l
      rw [l,zero_add]
      have h : (-1+(s.Q:ℤ)) % (s.Q:ℤ) = -1 % (s.Q:ℤ) := by simp
      rw [← h,Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · unfold innerAddr at i
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
  · simp only [endAddr,sign,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    split
    · rename_i l
      rw [l,sub_add_cancel,Int.emod_self]
    · unfold innerAddr at i
      rw [Int.emod_eq_of_lt (by omega) (by omega)]

/-- Off the matching end the next cell is a
sibling in the sense used by the domain proofs. -/
theorem tile_pair (j : Bool) (h : residueAt s z ≠ endAddr s j) :
    paired (tiled a n z) j := by
  let u := tiled a n z
  have e : (u.side j).addr.val = u.center.addr.val + sign j := by
    change (tile a n (z+sign j)).addr.val = (tile a n z).addr.val + sign j
    rw [(tile_data _ _ _).1,(tile_data _ _ _).1,tile_step z j,ite_eq_right h]
  refine ⟨rfl,⟨?_,?_⟩,⟨?_,?_⟩,Or.inl ⟨age_link _ _ j rfl e,e,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [tiled,tile,icy,jointCell,growthLink,gAgree]

/-- Every cell has no exposed edges, including
at a boundary between colonies. -/
theorem tile_unexposed (j : Bool) : ¬exposed (tiled a n z) j := by
  intro t
  by_cases k : residueAt s z = endAddr s j
  · apply t.2.2
    refine Or.inl ⟨rfl,?_⟩
    have h := (tile_data a n z).2.2.2
    change (tile a n z).addr.val % (s.Q:ℤ) = endAddr s j
    rw [(tile_data _ _ _).1,Int.emod_eq_of_lt h.1 h.2,k]
  exact t.2.1 (tile_pair _ _ _ _ k)

end
end Gacs.Paper.Fourteen
