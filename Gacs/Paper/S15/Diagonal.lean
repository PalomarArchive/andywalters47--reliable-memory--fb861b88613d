module

public import Gacs.Paper.S15.Corner

/-! Algorithm 13.1 in a changing fragment.
A stored value too large in 14.3 certifies
specific earlier links on a diagonal. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {z x : ℤ} {b d i : ℕ} {j : Bool}

/-- An actual high stored depth after
a legal update entails a sibling in this
colony at the previous read, and a large
previous count at the next physical site. -/
theorem high_step (g : Grid A) (w : Fourteen.watches A.M A.F) (p : producedRow A x b)
    (l : d+1 < healSpan) (k : d+1 < (observedDepth A x (b+1) j).val) :
    siblings (face A x b) (face A (x+sign j) b) j ∧
    ¬endCell j (face A x b).toHead ∧ d < (observedDepth A (x+sign j) b j).val := by
  have q : Lent (scan A x b) j (observedDepth A x (b+1) j) := (w _ _ _ p j).1
  have m := q.high l k
  have f : (scan A x b).side j = A.F (A.h (x+sign j) b) := by
    have h := (location A.M.L A.F (B := A.M.B) (x := x) (w := atTime A.h b) m.1.1.1).2.2
    rw [show Ten.shift x j A.M.B = x+sign j by rw [g.width]; cases j <;>
      simp [Ten.shift,sign,sub_eq_add_neg]] at h
    exact h
  obtain ⟨⟨⟨_,h⟩,u⟩,v⟩ := m
  change siblings (face A x b) ((scan A x b).side j).toCell j at h
  rw [f] at h v
  exact ⟨h,u,v⟩

/-- On a diagonal of d produced updates
the first d prior links are certified, even
if a later change severed one or more. -/
theorem diagonal (g : Grid A) (w : Fourteen.watches A.M A.F) (a : d ≤ b) (l : d < healSpan)
    (k : d < (observedDepth A z b j).val)
    (p : ∀ i < d, producedRow A (ray z j i) (b-(i+1))) :
    ∀ i < d, siblingsIn (sites A z j (b-(i+1))) j i := by
  have h : ∀ i ≤ d, d-i < (observedDepth A (ray z j i) (b-i) j).val := by
    intro i
    induction i with
    | zero => simpa [ray] using (fun _ : 0 ≤ d => k)
    | succ i ih =>
      intro v
      have r := ih (by omega)
      rw [show d-i = d-(i+1)+1 by omega,show b-i = b-(i+1)+1 by omega] at r
      rw [ray_step]
      exact (high_step A g w (p i v) (by omega) r).2.2
  intro i v
  have r := h i v.le
  rw [show d-i = d-(i+1)+1 by omega,show b-i = b-(i+1)+1 by omega] at r
  obtain ⟨m,u,_⟩ := high_step A g w (p i v) (by omega) r
  simp only [siblingsIn,sites,joins,ray_step]
  exact ⟨m,(same_colony m).mpr u⟩

end
end Gacs.Paper.Fifteen
