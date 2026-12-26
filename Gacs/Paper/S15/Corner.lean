module

public import Gacs.Paper.S15.Limit

/-! Use L13.12 and 14.3 on the actual
unpaired inner endpoint found in p.148.
Distinguish the two legitimate exceptions
from a stored counter not yet refreshed. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {z x l r : ℤ} {b n a f : ℕ} {j : Bool} {ps : List Event}

def fronts (x : Cell s) (j : Bool) :=
  (x.kind.extension j ∧ expanding x.toHead) ∨
    (x.kind = .germ ∧ outward x j ∧ x.age.val < s.stop)

def reads (x : ℤ) (b : ℕ) := basis (scan A x b)
def observedDepth (x : ℤ) (b : ℕ) := (A.F (A.h x b)).depth

/-- Every unpaired interior edge that
does not cause a Purge invocation must
be a protected front or a member whose
stored inward depth is greater than Δ. -/
theorem protected_or_stale (g : Grid A) (h : liveAt A z b)
    (w : ¬endCell j (face A (lastSite A z b j) b).toHead) :
    let y := lastSite A z b j
    purgeGuard (reads A y b) (observedDepth A y b) j ∨
      fronts (face A y b) j ∨
      ((face A y b).kind = .member ∧ delta < (observedDepth A y b (!j)).val) := by
  let y := lastSite A z b j
  have k : (face A y b).kind.live := (last_info A h j).1
  by_cases v : legitimate (face A y b) j
  · rcases v with v|v|v|v
    · exact False.elim (w v.2)
    · exact Or.inr (Or.inl (Or.inl v))
    · exact False.elim (w v.2.2)
    exact Or.inr (Or.inl (Or.inr
      ⟨v.1,v.2.1,v.2.2.resolve_right (fun e => w (germ_end e))⟩))
  have d : exposed (reads A y b) j := ⟨k,unpaired A g w,v⟩
  by_cases t : (observedDepth A y b (!j)).val ≤ delta
  · exact Or.inl ⟨d,Or.inl t⟩
  by_cases u : (face A y b).kind = .member
  · exact Or.inr (Or.inr ⟨u,lt_of_not_ge t⟩)
  exact Or.inl ⟨d,Or.inr (Or.inl u)⟩

/-- On each row under consideration
either a skirting exit exists, or a true
small fragment reaches a non-boundary
endpoint with the precise Purge, protection
or stale-counter alternatives. -/
theorem skirt_edge (g : Grid A) (h : Strip A l r a f n) (m : a ≤ f)
    (e : f+2 ≤ b) (u : l-5 < z) (v : z < r+3)
    (suf : stretch A z b ps x n) (no : ¬ access A x a n) :
    ∃ j, let y := lastSite A z b j
         ¬endCell j (face A y b).toHead ∧ trueDepth A y b (!j) < delta ∧
           (purgeGuard (reads A y b) (observedDepth A y b) j ∨
            fronts (face A y b) j ∨
            ((face A y b).kind = .member ∧ delta < (observedDepth A y b (!j)).val)) := by
  have d := (shallow_pair A g h m e u v suf no).2
  have k := suf.2.2.2.2
  obtain ⟨j,c⟩ := one_interior A k d
  exact ⟨j,c,small_inside A d j,protected_or_stale A g k c⟩

end
end Gacs.Paper.Fifteen
