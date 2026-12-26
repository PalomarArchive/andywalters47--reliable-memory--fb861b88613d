module

public import Gacs.Paper.S15.Diagonal

/-! Apply the diagonal depth test to the true
short fragment of p.148 using only the marks
inside the inspected rectangle. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {z x l r : ℤ} {b n a f i : ℕ} {j : Bool} {ps : List Event}

/-- From either end all d sites of the
inward depth test remain strictly between
the two clean rims. -/
theorem inside_probe (u : l-5 < z) (v : z < r+3)
    (w : ∀ j, trueDepth A z b j ≤ steps l r z j)
    (e : i < trueDepth A (lastSite A z b j) b (!j)) :
    l-5 < ray (lastSite A z b j) (!j) i ∧ ray (lastSite A z b j) (!j) i < r+3 := by
  have g := e.trans_le (from_last A z b j)
  have d := w false
  have k := w true
  have q : |l-5-z| = -(l-5-z) := abs_of_neg (by omega)
  have o : |r+3-z| = r+3-z := abs_of_pos (by omega)
  simp [steps,rim,q,o] at d k
  cases j <;> simp [tailLen,ray,lastSite,sign] at g ⊢ <;> omega

/-- The charge of Δ fresh rows suffices
for each needed actual production. -/
theorem actual_probe (g : Grid A) (h : Strip A l r a f n)
    (m : a ≤ f) (e : f+1+delta ≤ b) (t : b ≤ n)
    (u : l-5 < z) (v : z < r+3) (w : ∀ j, trueDepth A z b j ≤ steps l r z j)
    (i' : i < trueDepth A (lastSite A z b j) b (!j)) :
    producedRow A (ray (lastSite A z b j) (!j) i) (b-(i+1)) := by
  have d := small_inside A
    ((Nat.add_le_add (w false) (w true)).trans (rim_dist u v h.size.2).1) j
  obtain ⟨c,k⟩ := inside_probe A u v w i'
  apply g.correct
  · by_contra q
    have l := h.area _ (by omega) (by omega) _ (by omega) (by omega) q
    omega
  intro x p
  rw [abs_le] at p
  by_contra q
  have l := h.area x (by omega) (by omega) _ (by omega) (by omega) q
  omega

def lostOn (x : ℤ) (b : ℕ) (j : Bool) :=
  ∃ i < trueDepth A x b j, siblingsIn (sites A x j (b-(i+1))) j i ∧
    ¬siblingsIn (sites A x j b) j i

/-- A stale overestimate forces a particular
lost in-colony sibling link at a known lag. -/
theorem shrinking (g : Grid A) (h : Strip A l r a f n)
    (m : a ≤ f) (e : f+1+delta ≤ b) (t : b ≤ n)
    (u : l-5 < z) (v : z < r+3) (w : ∀ j, trueDepth A z b j ≤ steps l r z j)
    (y : Fourteen.watches A.M A.F)
    (k : delta < (observedDepth A (lastSite A z b j) b (!j)).val) :
    lostOn A (lastSite A z b j) b (!j) := by
  have d := small_inside A
    ((Nat.add_le_add (w false) (w true)).trans (rim_dist u v h.size.2).1) j
  have q := diagonal A g y (by omega) (d.trans (by decide : delta < healSpan))
    (d.trans k) (fun _ l => actual_probe A g h m e t u v w l)
  have p := depth_pos A (lastSite A z b j) b (!j)
  have i : tailLen A (lastSite A z b j) b (!j) < trueDepth A (lastSite A z b j) b (!j) :=
    by unfold tailLen; omega
  exact ⟨_,i,q _ i,(until_end A _ _ _).2⟩

end
end Gacs.Paper.Fifteen
