module

public import Gacs.Paper.S15.Fragment

/-! The inward true depth at either end
of the fragment and the actual exposure test
needed by Algorithm 14.3. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {z : ℤ} {b i : ℕ} {j : Bool}

/-- Remove i steps from a sibling trace.
The remainder starts at the reached site. -/
theorem remaining {d : ℕ} (h : i+d < trueDepth A z b j) :
    d < trueDepth A (ray z j i) b j := by
  apply (depth_on A).mpr
  intro m t
  have k := (depth_on A).mp h (i+m) (by omega)
  have q : ∀ l, ray z j (i+l) = ray (ray z j i) j l := by
    intro l
    unfold ray; push_cast; ring
  simpa only [Nat.zero_add,Nat.add_assoc,siblingsIn,joins,sites,q] using k

/-- Starting from the last live site,
one cannot get farther inward than the
opposite end of the original fragment. -/
theorem from_last (z : ℤ) (b : ℕ) (j : Bool) :
    trueDepth A (lastSite A z b j) b (!j) ≤ tailLen A z b j + trueDepth A z b (!j) := by
  by_contra! k
  have v := remaining A k
  have e : ray (lastSite A z b j) (!j) (tailLen A z b j) = z := by
    unfold lastSite ray
    rw [reverse_sign]
    ring
  rw [e] at v
  exact lt_irrefl _ v

/-- The true inward depth at either
end of a blocked run is strictly below Δ. -/
theorem small_inside (h : trueDepth A z b false + trueDepth A z b true ≤ delta) (j : Bool) :
    trueDepth A (lastSite A z b j) b (!j) < delta := by
  have q := depth_pos A z b j
  have t := from_last A z b j
  unfold tailLen at t
  cases j <;> simp only [Bool.not_false,Bool.not_true] at t ⊢ <;> omega

/-- At an endpoint inside the colony,
the actual local view cannot see a sibling
in the outgoing direction. -/
theorem unpaired (g : Grid A)
    (h : ¬endCell j (face A (lastSite A z b j) b).toHead) :
    ¬paired (basis (scan A (lastSite A z b j) b)) j := by
  rintro ⟨d,e⟩
  have a := (location A.M.L A.F (B := A.M.B) (x := lastSite A z b j)
    (w := atTime A.h b) d).2.2
  have eq : Ten.shift (lastSite A z b j) j A.M.B =
      ray z j (tailLen A z b j + 1) := by
    rw [ray_step,g.width]
    cases j <;> simp [Ten.shift,sign,lastSite,sub_eq_add_neg]
  rw [eq] at a
  change siblings (face A (lastSite A z b j) b)
    (view A.M.L A.F A.M.B (atTime A.h b) (lastSite A z b j) |>.side j).toCell j at e
  rw [a] at e
  exact (until_end A z b j).2 ⟨e,(same_colony e).mpr h⟩

end
end Gacs.Paper.Fifteen
