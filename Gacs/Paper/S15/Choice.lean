module

public import Gacs.Paper.S15.Shrink

/-! L15.5 p.148. Join the escape, exposure,
true depth and observed depth arguments. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {z x l r : ℤ} {b n a f : ℕ} {j : Bool} {ps : List Event}

/-- The only lost link that can witness
the excess is precisely the first failed
test at the present date. -/
theorem loss_date (h : lostOn A z b j) :
    siblingsIn (sites A z j (b-trueDepth A z b j)) j (tailLen A z b j) ∧
      ¬siblingsIn (sites A z j b) j (tailLen A z b j) := by
  obtain ⟨i,e,t,d⟩ := h
  have l : ¬ i < tailLen A z b j := by
    intro p
    have w := (until_end A z b j).1 _ p
    rw [Nat.zero_add] at w
    exact d w
  have m : i+1 = trueDepth A z b j := by unfold tailLen at l; omega
  rw [m] at t
  have q : tailLen A z b j = i := by unfold tailLen; omega
  rw [q]
  exact ⟨t,d⟩

/-- On a short blocked fragment after the
depth propagation charge, an inner endpoint
must be protected, have lost a specific old
inward sibling test, or meet the actual
Purge guard. No stationarity is assumed. -/
theorem next_purge (g : Grid A) (h : Strip A l r a f n)
    (m : a ≤ f) (e : f+1+delta ≤ b) (u : l-5 < z) (v : z < r+3)
    (suf : stretch A z b ps x n) (y : Fourteen.watches A.M A.F) :
    access A x a n ∨
      ∃ j, let i := lastSite A z b j
           ¬endCell j (face A i b).toHead ∧ trueDepth A i b (!j) < delta ∧
           (purgeGuard (reads A i b) (observedDepth A i b) j ∨
            fronts (face A i b) j ∨
            ((face A i b).kind = .member ∧ lostOn A i b (!j))) := by
  by_cases no : access A x a n
  · exact Or.inl no
  have d : f+2 ≤ b := by unfold delta at e; omega
  obtain ⟨j,k,t,p⟩ := skirt_edge A g h m d u v suf no
  refine Or.inr ⟨j,k,t,?_⟩
  rcases p with k|k|⟨c,k⟩
  · exact Or.inl k
  · exact Or.inr (Or.inl k)
  have w := (shallow_pair A g h m d u v suf no).1
  have q := suf.2.1
  exact Or.inr (Or.inr ⟨c,shrinking A g h m e (by omega) u v w y k⟩)

end
end Gacs.Paper.Fifteen
