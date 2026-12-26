module

public import Gacs.Paper.S15.Rim

/-! L15.5 p.148. A continuous within-colony
run from the tracing point to the rim in the
backward reading gives precisely the sibling
chain in the forward reading. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {j : Bool} {x y : ℤ} {k i b : ℕ}

/-- Reflection of positions on a scanned
ray about its terminal point. -/
theorem reflect (p : ray x j k = y) (e : i ≤ k) :
    ray y (!j) i = ray x j (k-i) := by
  rw [←p]
  unfold ray
  rw [Nat.cast_sub e]
  cases j <;> simp [sign] <;> omega

/-- A sibling step inside the colony is
still inside it on the reversed path. -/
theorem reversed_in {z w : Cell s} (h : siblings z w j)
    (d : index w.toHead = index z.toHead + sign j) :
    siblings w z (!j) ∧ ¬endCell (!j) w.toHead := by
  have e := swap _ _ _ h
  refine ⟨e,(same_colony e).mp ?_⟩
  cases j <;> simp [sign] at d ⊢ <;> omega

/-- Reversing a k-link run of siblingsIn
gives both actual sibling tests and the
absence of crossings at every new index. -/
theorem reverse_edges (p : ray x j k = y) (d : span (siblingsIn (sites A x j b) j) 0 k)
    (e : i < k) :
    siblings (sites A y (!j) b i) (sites A y (!j) b (i+1)) (!j) ∧
      ¬endCell (!j) (sites A y (!j) b i).toHead := by
  have h := d (k-(i+1)) (by omega)
  simp only [Nat.zero_add,siblingsIn,joins,show k-(i+1)+1 = k-i by omega,sites] at h
  unfold sites
  rw [reflect p e.le,reflect p e]
  exact reversed_in h.1 h.2

/-- A ray of positive length supplies
every live site as well, including the
final endpoint. -/
theorem reverse_domain (p : ray x j k = y) (d : span (siblingsIn (sites A x j b) j) 0 k)
    (e : 0 < k) : domain (!j) (sites A y (!j) b) (k+1) := by
  have u := fun i (v : i < k) => (reverse_edges A p d v).1
  constructor
  · intro i t
    by_cases h : i < k
    · exact (u i h).1
    have w : i = k-1+1 := by omega
    rw [w]
    exact (u (k-1) (by omega)).2.1
  exact fun i h => u i (by omega)

end
end Gacs.Paper.Fifteen
