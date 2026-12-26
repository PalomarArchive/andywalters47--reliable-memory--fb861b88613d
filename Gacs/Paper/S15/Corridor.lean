module

public import Gacs.Paper.S15.Bridge

/-! Construct the consecutive horizontal
part of 15.5 from a real D13.7 domain.
At a crossing of colony boundaries the
age bound is imposed on the entire series,
as in the statement on p.148. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x y : ℤ} {n k : ℕ} {j : Bool}

def ray (y : ℤ) (j : Bool) (i : ℕ) := y+(i:ℤ)*sign j

def sites (y : ℤ) (j : Bool) (n i : ℕ) :=
  face A (ray y j i) n

structure Corridor (x y : ℤ) (n k : ℕ) (j : Bool) : Prop where
  ends : ray y j k = x
  count : k ≤ delta
  chain : domain j (sites A y j n) (k+1)
  clear : ∀ i, i < k → shortClean A (min (ray y j i) (ray y j (i+1))) n
  inward : ∀ i, i < k → endCell j (sites A y j n i).toHead →
    ahead (sites A y j n i) (sites A y j n (i+1)) ∧
    ∀ l, l ≤ k → (sites A y j n l).age.val < s.stop+delta

/-- The coordinate displacement of a single
ordered move along this line is the indicated
unit sign. -/
theorem ray_step (y : ℤ) (j : Bool) (k : ℕ) :
    ray y j (k+1) = ray y j k + sign j := by
  unfold ray; push_cast; ring

/-- A sibling domain and the boundary
conditions certify every step, with the
region of the actual earlier row checked. -/
theorem each_side (g : Grid A) (d : Corridor A x y n k j) (i : ℕ) (h : i < k) :
    sideways A (tick (ray y j i) n) (tick (ray y j (i+1)) n) := by
  apply directed_side A g (ray_step ..) (d.clear _ h) (d.chain.2 i (by omega))
  by_cases e : endCell j (sites A y j n i).toHead
  · obtain ⟨a,b⟩ := d.inward i h e
    exact Or.inr ⟨a,b _ (by omega),b _ (by omega)⟩
  exact Or.inl e

/-- Construct exactly k consecutive
horizontal steps, retaining every incident
vertex of the domain in the path. -/
theorem walk (g : Grid A) (d : Corridor A x y n k j) :
    ∃ ps, Chain (sideways A) (tick y n) ps (tick x n) ∧ ps.length = k ∧
      ∀ i ≤ k, vertex (tick y n) ps (tick (ray y j i) n) := by
  suffices z : ∀ l ≤ k, ∃ ps, Chain (sideways A) (tick y n) ps (tick (ray y j l) n) ∧
      ps.length = l ∧ ∀ i ≤ l, vertex (tick y n) ps (tick (ray y j i) n) by
    obtain ⟨ps,c,e,m⟩ := z k le_rfl
    rw [d.ends] at c
    exact ⟨ps,c,e,m⟩
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨[],?_,rfl,?_⟩
    · simp only [ray,Nat.cast_zero,zero_mul,add_zero]
      exact .nil _
    intro i h
    have f : i = 0 := by omega
    simp [vertex,f,ray]
  | succ l ih =>
    intro h
    obtain ⟨ps,c,e,m⟩ := ih (by omega)
    refine ⟨_,join c (.step (each_side A g d _ h) (.nil _)),?_,?_⟩
    · simp [e]
    intro i b
    change _ ∈ (tick y n :: ps) ++ [tick (ray y j (l+1)) n]
    rw [List.mem_append]
    rcases lt_or_eq_of_le b with f|f
    · exact Or.inl (m i (by omega))
    exact Or.inr (by simp [f])

end
end Gacs.Paper.Fifteen
