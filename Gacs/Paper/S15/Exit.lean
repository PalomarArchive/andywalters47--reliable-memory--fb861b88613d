module

public import Gacs.Paper.S15.Reverse

/-! D13.8 and L15.5. If the true depth
at the tracing site is large enough in either
direction, the backward scan can skirt the
island by staying inside the colony. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {l r x z : ℤ} {a n f b k : ℕ} {j : Bool} {ps : List Event}

def trueDepth (z : ℤ) (b : ℕ) (j : Bool) :=
  lengthFrom (siblingsIn (sites A z j b) j) 0 s.Q

/-- Apply the depth definition to the
actual letters on the ray. -/
theorem depth_on :
    k < trueDepth A z b j ↔ span (siblingsIn (sites A z j b) j) 0 k :=
  depth_spec (c := sites A z j b) (j := j) (fun _ h => h.2)

/-- Every point of the forward return lies
between the tracing site and the clean rim. -/
theorem within_rim (p : ray z j k = rim l r j) (u : l-5 < z) (v : z < r+3)
    {i : ℕ} (t : i ≤ k) :
    l-5 ≤ ray (rim l r j) (!j) i ∧ ray (rim l r j) (!j) i ≤ r+3 := by
  rw [reflect p t]
  cases j <;> simp [rim,ray,sign] at p ⊢ <;> omega

/-- This needs no age or boundary
hypothesis, since there is no crossing. -/
theorem inside_exit (h : Strip A l r a f n) (m : a ≤ f) (e : f+2 ≤ b) (q : b ≤ n)
    (u : l-5 < z) (v : z < r+3)
    (d : steps l r z j < trueDepth A z b j) :
    Corridor A z (rim l r j) b (steps l r z j) (!j) := by
  obtain ⟨p,t,w⟩ := (rim_dist u v h.size.2).2 j
  have l' := (depth_on A).mp d
  refine ⟨?_,t,reverse_domain A w l' p,?_,?_⟩
  · rw [reflect w le_rfl,Nat.sub_self]
    simp [ray]
  · intro i c
    have y := within_rim w u v c.le
    have y' := within_rim w u v c
    exact strip_clean A h q m e (le_min y.1 y'.1) ((min_le_left _ _).trans y.2)
  intro i c k
  exact False.elim ((reverse_edges A w l' c).2 k)

/-- If the proposed detour is unavailable,
both true depths stop before the rim and
the two counts sum to at most Δ. The tracing
site itself has been counted twice. -/
theorem shallow_pair (g : Grid A) (h : Strip A l r a f n) (m : a ≤ f)
    (e : f+2 ≤ b) (u : l-5 < z) (v : z < r+3)
    (suf : stretch A z b ps x n) (no : ¬ access A x a n) :
    (∀ j, trueDepth A z b j ≤ steps l r z j) ∧
      trueDepth A z b false + trueDepth A z b true ≤ delta := by
  have w := suf.2.1
  have q : b ≤ n := by omega
  have d : ∀ j, trueDepth A z b j ≤ steps l r z j := by
    intro j
    by_contra! f
    exact no ⟨b,by omega,z,_,_,_,ps,suf,inside_exit A h m e q u v f,clear_rim A g h q j⟩
  exact ⟨d,(Nat.add_le_add (d false) (d true)).trans (rim_dist u v h.size.2).1⟩

end
end Gacs.Paper.Fifteen
