module

public import Gacs.Paper.S13.EndCell

/-! Algorithm 13.2 after #4067. Read the donor count
in the direction of copying, on a link of the colony.
Keep the opposite local test. D9.6 resolves competing
writes with the left one first. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {α : Type} (x : Track α) (y : Bool → Track α)
  (inside : Bool → Prop) (ready : Prop)

def request (j : Bool) :=
  ready ∧ inside j ∧ ((y j).seen j).val = healSpan ∧ (x.seen (!j)).val < healSpan

def maintain : Track α :=
  ⟨if request x y inside ready false then (y false).field
   else if request x y inside ready true then (y true).field
   else x.field, watchField x y inside⟩

/-- The chosen bit or command is retained or comes
from an eligible donor, including in a tie. -/
theorem copied (v : α) (old : x.field = v)
    (ok : ∀ j, request x y inside ready j → (y j).field = v) :
    (maintain x y inside ready).field = v := by
  unfold maintain
  split
  · exact ok _ (by assumption)
  · split
    · exact ok _ (by assumption)
    · exact old

/-- A unique eligible donor always supplies the
copy, regardless of priority. -/
theorem single (j : Bool) (good : request x y inside ready j)
    (no : ¬request x y inside ready (!j)) :
    (maintain x y inside ready).field = (y j).field := by
  cases j
  · simp [maintain,good]
  · simp only [Bool.not_true] at no
    simp [maintain,good,no]

/-- A direction opposite a saturated local counter
cannot supply the new field value via that direction. -/
theorem refused (j : Bool) (high : (x.seen (!j)).val = healSpan) :
    ¬ request x y inside ready j := by
  simp [request,high]

/-- A true inward link with an agreeing field
inherits saturation from its neighbor. -/
theorem step_seen (j : Bool) (l : inside j) (h : x.field = (y j).field)
    (v : ((y j).seen j).val = healSpan) :
    ((maintain x y inside ready).seen j).val = healSpan := by
  simp [maintain,watchField,watch,l,h,count,v,healSpan,delta]

/-- A broken field link resets the count in one
update. A live link can increment the donor count by
at most one. -/
theorem step_le (j : Bool) :
    ((maintain x y inside ready).seen j).val ≤
      if inside j then ((y j).seen j).val+1 else 1 := by
  simp only [maintain,watchField,watch,count]
  split
  · rename_i h; rw [ite_eq_left h.1]; simp only; omega
  · simp only; split <;> omega

def sides (out : Bool) (x : ℕ → Track α) (i : ℕ) (j : Bool) :=
  if j = out then x (i-1) else x (i+1)
def onSide (out : Bool) (i : ℕ) (j : Bool) :=
  j ≠ out ∨ i ≠ 0

def cellStep (out : Bool) (x : ℕ → Track α) (i : ℕ) (enabled : Prop) :=
  maintain (x i) (sides out x i) (onSide out i) enabled

/-- A free end and its first neighbors get bounded
outward counts from the boundary, independently of any
field or previous counter value. -/
theorem limit_out (out : Bool) (x : ℕ → Track α) (i : ℕ) (enabled : Prop)
    (prev : i ≠ 0 → ((x (i-1)).seen out).val ≤ i) :
    ((cellStep out x i enabled).seen out).val ≤ i+1 := by
  apply (step_le _ _ _ _ _).trans
  simp only [onSide,ne_eq,not_true_eq_false,false_or,sides,ite_true]
  split
  · exact Nat.succ_le_succ (prev (by assumption))
  · omega

/-- When the outward counts have drained below the
cap and the inward donor is saturated, a ready cell
necessarily copies inward information. -/
theorem inward (out : Bool) (x : ℕ → Track α) (i : ℕ)
    (self : ((x i).seen out).val < healSpan)
    (prev : i ≠ 0 → ((x (i-1)).seen out).val < healSpan)
    (next : ((x (i+1)).seen (!out)).val = healSpan) :
    (cellStep out x i True).field = (x (i+1)).field := by
  unfold cellStep
  have g : request (x i) (sides out x i) (onSide out i) True (!out) := by
    simp [request,onSide,sides,next,self]
  have b : ¬ request (x i) (sides out x i) (onSide out i) True (!(!out)) := by
    simp only [request,onSide,Bool.not_not,ne_eq,not_true_eq_false,false_or,sides,ite_true]
    rintro ⟨_,e,h,_⟩; exact (prev e).ne h
  rw [single _ _ _ _ _ g b]
  simp [sides]

end
end Gacs.Paper.Thirteen
