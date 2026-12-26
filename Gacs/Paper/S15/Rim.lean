module

public import Gacs.Paper.S15.Detour

/-! L15.5 p.148. Use the full 10.15 intervals,
including their asymmetric last site at B=1.
Cut off possible positions at the first y on each
side unaffected even via neighbors. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {l r x : ℤ} {a f n b : ℕ}

def rim (l r : ℤ) (j : Bool) : ℤ := if j then r+3 else l-5
def steps (l r x : ℤ) (j : Bool) : ℕ := |rim l r j-x|.toNat

structure Strip (l r : ℤ) (a f n : ℕ) : Prop where
  size : l ≤ r ∧ r-l ≤ 12
  base : ∀ i, l-7 ≤ i → i ≤ r+5 → authored A i a
  area : ∀ i, l-8 ≤ i → i ≤ r+7 → ∀ t, a ≤ t → t ≤ n → ¬intact A i t →
    l ≤ i ∧ i < r ∧ t ≤ f

/-- Both extremal sites have the whole
via-neighbor band until the observation date.
The right edge of I₁ extends four sites. -/
theorem clear_rim (g : Grid A) (h : Strip A l r a f n)
    (k : b ≤ n) (j : Bool) : band A (rim l r j) a b := by
  have q := h.size.1
  constructor
  · intro i d
    rw [abs_le] at d
    cases j <;> simp [rim] at d <;> exact h.base i (by omega) (by omega)
  rintro t e p ⟨i,c,d⟩
  rw [Ten.in_I,g.width] at c
  cases j <;> simp [rim] at c <;>
    have w := h.area i (by omega) (by omega) t e (by omega) (fun v => v d) <;> omega

/-- The possible interior has at most
nineteen sites for a 12-site island. From any
one of them each escape needs at most Δ
steps in the corrected parameters. -/
theorem rim_dist (u : l-5 < x) (v : x < r+3) (w : r-l ≤ 12) :
    steps l r x false + steps l r x true ≤ delta ∧
    ∀ j, 0 < steps l r x j ∧ steps l r x j ≤ delta ∧
      ray x j (steps l r x j) = rim l r j := by
  have c : |l-5-x| = -(l-5-x) := abs_of_neg (by omega)
  have d : |r+3-x| = r+3-x := abs_of_pos (by omega)
  constructor
  · simp [steps,rim,c,d,delta]; omega
  intro j
  cases j <;> simp [steps,rim,c,d,ray,sign,delta] <;> omega

/-- Once a row is at least two ticks
above all marks, the short interval of each
potential horizontal link there is clean. -/
theorem strip_clean (h : Strip A l r a f n) (k : b ≤ n)
    (m : a ≤ f) (e : f+2 ≤ b) {y : ℤ} (p : l-5 ≤ y) (q : y ≤ r+3) :
    shortClean A y b := by
  intro i d t
  constructor <;> by_contra z
  · have c := h.area i (by omega) (by omega) b (by omega) k z
    omega
  have c := h.area i (by omega) (by omega) (b-1) (by omega) (by omega) z
  omega

end
end Gacs.Paper.Fifteen
