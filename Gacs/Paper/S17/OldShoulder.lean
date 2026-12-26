module

public import Gacs.Paper.S17.RealAddresses

/-! 17.2 → RepairInterval.rear. Every retained donor next to the original opening is a true end or has a retained sibling in the other direction. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

namespace OldRow
variable (h : OldRow A o rim a)
include h

/-- The original address is its own residue in the colony. -/
theorem index_at (k : i < s.Q) (m : member A (baseAt A o i) a) :
    index (A.F (A.h (baseAt A o i) a)).toHead = i := by
  change (row A o a i).addr.val % (s.Q:ℤ) = _
  rw [h.placed _ k m,Int.emod_eq_of_lt (by omega) (by omega)]

/-- The geometric support hypothesis concerns the donor immediately
next to a missing member. For either direction it follows from the old
row, including both possibilities of a damaged endpoint. -/
theorem backs (x₀ : x ∈ rimSpace A o) (absent : ¬member A x a)
    (j : Bool) (loc : near A x j ∈ rimSpace A o) (old : member A (near A x j) a) :
    endCell j (A.F (A.h (near A x j) a)).toHead ∨
    (near A (near A x j) j ∈ rimSpace A o ∧ member A (near A (near A x j) j) a ∧
      Gap15.neighborsAt A (near A x j) j a) := by
  obtain ⟨i,iq,rfl⟩ := x₀
  have gap := mt (h.visible i iq).mpr absent
  obtain ⟨k,kq,eq⟩ := loc
  rw [eq] at old ⊢
  have arm₀ := (h.visible _ kq).mp old
  cases j
  · have pos : near A (near A (baseAt A o i) false) true = baseAt A o i :=
      Gap15.back_site A _ false
    rw [eq,forward_site] at pos
    have key := base_unique pos
    cases k with
    | zero =>
      left
      unfold endCell
      rw [h.index_at kq old]
      rfl
    | succ l =>
      right
      have lp : l < s.Q := by omega
      rw [prior_site]
      refine ⟨⟨l,lp,rfl⟩,(h.visible l lp).mpr (by omega),?_⟩
      unfold Gap15.neighborsAt
      rw [prior_site]
      exact Thirteen.swap _ _ _ (h.links l kq (.inl (by omega)))
  rw [forward_site] at eq
  have key := base_unique eq
  by_cases end₀ : k+1 = s.Q
  · left
    unfold endCell
    rw [h.index_at kq old]
    simp [endAddr]
    omega
  right
  have next : k+1 < s.Q := by omega
  rw [forward_site]
  refine ⟨⟨k+1,next,rfl⟩,(h.visible _ next).mpr (by omega),?_⟩
  unfold Gap15.neighborsAt
  rw [forward_site]
  exact h.links k next (.inr (by omega))

end OldRow

end
end Gacs.Paper.Seventeen
