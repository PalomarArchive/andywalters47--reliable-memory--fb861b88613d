module

public import Gacs.Paper.S15.Exit

/-! Both ends of the short fragment
in L15.5. Work with maximal within-colony
sibling segments in D13.8. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {z : ℤ} {b i : ℕ} {j : Bool}

def tailLen (z : ℤ) (b : ℕ) (j : Bool) := trueDepth A z b j - 1
def lastSite (z : ℤ) (b : ℕ) (j : Bool) := ray z j (tailLen A z b j)

/-- True depth includes the cell itself
irrespective of the next sibling test. -/
theorem depth_pos (z : ℤ) (b : ℕ) (j : Bool) : 0 < trueDepth A z b j :=
  (depth_on A).mpr (by simp [span])

/-- Retain all the links up to and
excluding the first failed in-colony test. -/
theorem until_end (z : ℤ) (b : ℕ) (j : Bool) :
    span (siblingsIn (sites A z j b) j) 0 (tailLen A z b j) ∧
      ¬siblingsIn (sites A z j b) j (tailLen A z b j) := by
  have p := depth_pos A z b j
  have q : tailLen A z b j + 1 = trueDepth A z b j := by unfold tailLen; omega
  have t := (depth_on A (z := z) (j := j) (b := b)).mp
    (by omega : tailLen A z b j < trueDepth A z b j)
  refine ⟨t,fun e => ?_⟩
  have w : span (siblingsIn (sites A z j b) j) 0 (tailLen A z b j+1) := by
    intro m d
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ d) with h|h
    · exact t m h
    simpa only [Nat.zero_add,h] using e
  have d := (depth_on A).mpr w
  omega

/-- Each endpoint is live and carries
the unique residue given by the initial
address plus its displacement. -/
theorem last_info (h : liveAt A z b) (j : Bool) :
    liveAt A (lastSite A z b j) b ∧
      index (face A (lastSite A z b j) b).toHead =
        index (face A z b).toHead + (tailLen A z b j:ℤ)*sign j := by
  have t := (until_end A z b j).1
  have e := span_pos (c := sites A z j b) (j := j) (fun _ a => a.2) t
  constructor
  · cases d : tailLen A z b j with
    | zero => simpa [lastSite,d,ray] using h
    | succ i =>
      have w := (t i (by omega)).1.2.1
      rw [Nat.zero_add] at w
      unfold lastSite
      rw [d]
      exact w
  simpa only [Nat.zero_add,sites,ray,Nat.cast_zero,zero_mul,add_zero,lastSite] using e

/-- A fragment of length below Q cannot
end at a colony boundary on both sides. -/
theorem one_interior (h : liveAt A z b)
    (d : trueDepth A z b false + trueDepth A z b true ≤ delta) :
    ∃ j, ¬endCell j (face A (lastSite A z b j) b).toHead := by
  by_contra! q
  have l := q false
  have r := q true
  have k := (stages s).1
  simp only [endCell,endAddr,(last_info A h _).2,tailLen,sign,Bool.false_eq_true,
    ite_false,ite_true,mul_neg_one,mul_one] at l r
  unfold delta at d
  omega

end
end Gacs.Paper.Fifteen
