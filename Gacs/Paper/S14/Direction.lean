module

public import Gacs.Paper.S14.Across

/-! Corrected Freeze propagation after #4120–4121.
Part (1) and the coolTime delay are unchanged. Each input
tested in part (2) is from a sibling and points to a
defect farther in that same direction. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

def points (z : Pin) (j : Bool) :=
  if j then 0 < z.val else z.val < 0

def height (z : Pin) := z.val.natAbs

/-- The transfer increases absolute distance by
exactly one if the sign agrees with the direction.
The new pointer has that same sign. -/
theorem directed (z : Pin) (j : Bool) (m : running z) (p : points z j) :
    height (transfer z j m) = height z+1 ∧ points (transfer z j m) j := by
  cases j <;> simp [points,height,transfer,sign] at p ⊢ <;> omega

variable {s : Level} (u : Input (Cell s))

def receives (j : Bool) :=
  paired u j ∧ running (u.side j).frozen ∧ points (u.side j).frozen j

/-- Take the left marker unless the right one is strictly nearer its source. A stale run then loses to a
fresh one instead of clearing one pitch at a time. -/
def leftNearer :=
  receives u false ∧ (receives u true →
    height (u.side false).frozen ≤ height (u.side true).frozen)

def incoming :=
  if l : leftNearer u then some (transfer (u.side false).frozen false l.1.2.1)
  else if r : receives u true then some (transfer (u.side true).frozen true r.2.1)
  else none

def signedFreeze (w : Counter coolTime) :=
  thaw (if discrepancy u false then some (mark false)
    else if discrepancy u true then some (mark true)
    else incoming u) u.center.frozen w

/-- With no unsigned or nonsibling usable input, and no strictly
nearer marker on the right of a usable left one, the corrected rule
agrees with the original, including all timer actions. -/
theorem same_mark (w : Counter coolTime)
    (h : ∀ j, running (u.side j).frozen → paired u j ∧ points (u.side j).frozen j)
    (near : running (u.side false).frozen → running (u.side true).frozen →
      height (u.side false).frozen ≤ height (u.side true).frozen) :
    signedFreeze u w = freeze u w := by
  have e : ∀ j, receives u j ↔ running (u.side j).frozen :=
    fun j => ⟨fun y => y.2.1,fun y => ⟨(h j y).1,y,(h j y).2⟩⟩
  unfold signedFreeze freeze incoming fromSide leftNearer
  by_cases l : running (u.side false).frozen
  · by_cases r : running (u.side true).frozen
    · simp [e,l,r,near l r]
    · simp [e,l,r]
  · by_cases r : running (u.side true).frozen <;> simp [e,l,r]

/-- Without discrepancies the new rule either
uses the specified reset, or copies from a sibling
with a strictly shorter nonzero pointer. -/
theorem signed_source (w : Counter coolTime) (h : ∀ j, ¬discrepancy u j) :
    signedFreeze u w = thaw none u.center.frozen w ∨
    ∃ j, paired u j ∧ (u.side j).frozen.val ≠ 0 ∧
      height (signedFreeze u w).1 = height (u.side j).frozen+1 ∧
      points (signedFreeze u w).1 j := by
  unfold signedFreeze
  rw [ite_eq_right (h _),ite_eq_right (h _)]
  unfold incoming
  have b : ∀ j, receives u j → (u.side j).frozen.val ≠ 0 := by
    intro j p
    have c := p.2.2
    cases j <;> simp [points] at c <;> omega
  split
  · rename_i q
    exact Or.inr ⟨false,q.1.1,b _ q.1,directed _ _ q.1.2.1 q.1.2.2⟩
  split
  · rename_i q
    exact Or.inr ⟨true,q.1,b _ q,directed _ _ q.2.1 q.2.2⟩
  exact Or.inl rfl

end
end Gacs.Paper.Fourteen
