module

public import Gacs.Paper.S13.Refresh

/-! A strip of max-depth equal values with honest
inward counter lower bounds cannot be changed by the
corrected 13.2 alone. This supplies the donor in sweep. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {α : Type} {out : Bool} {n : ℕ} {b : α}

def fits (out : Bool) (b : α) (n i : ℕ) (x : Track α) :=
  x.field = b ∧
    i+1-n ≤ (x.seen out).val ∧
    n+healSpan-i ≤ (x.seen (!out)).val

def block (out : Bool) (b : α) (n : ℕ) (x : ℕ → Track α) :=
  ∀ i, n ≤ i → i < n+healSpan → fits out b n i (x i)

/-- A counter on a true link between agreeing fields
is at least the lesser of the cap and one plus any
known lower bound on the donor counter. -/
theorem step_ge (x : Track α) (y : Bool → Track α)
    (inside : Bool → Prop) (ready : Prop) (j : Bool)
    {k : ℕ} (maxK : k ≤ healSpan) (l : inside j)
    (g : x.field = (y j).field) (a : k ≤ ((y j).seen j).val+1) :
    k ≤ ((maintain x y inside ready).seen j).val := by
  simp only [maintain,watchField,watch,ite_eq_left (And.intro l g),count]
  omega

/-- In a supported block an outward copy would
have to read another cell of that block. Its leftmost
or rightmost cell is protected by the opposite counter. -/
theorem block_step {x : ℕ → Track α} (h : block out b n x) {i : ℕ}
    (l : n ≤ i) (r : i < n+healSpan) (active : Prop) :
    fits out b n i (cellStep out x i active) := by
  obtain ⟨f,j,k⟩ := h i l r
  unfold cellStep
  refine ⟨copied _ _ _ _ _ f ?_,?_,?_⟩
  · intro d t
    have a := t.2.2.2
    by_cases e : d = out
    · subst d
      simp only [sides,ite_true]
      exact (h (i-1) (by omega) (by omega)).1
    · have g : d = !out := by cases d <;> cases out <;> simp_all
      rw [g,Bool.not_not] at a
      simp only [sides,ite_eq_right e]
      exact (h (i+1) (by omega) (by omega)).1
  · by_cases e : i = n
    · rw [show i+1-n=1 by omega]
      exact ((maintain (x i) (sides out x i) (onSide out i) active).seen out).property.1
    · have a := h (i-1) (by omega) (by omega)
      apply step_ge
      · omega
      · exact Or.inr (by omega)
      · simp [sides,f,a.1]
      · simp only [sides,ite_true]
        have := a.2.1
        omega
  · by_cases e : i+1 = n+healSpan
    · rw [show n+healSpan-i=1 by omega]
      exact ((maintain (x i) (sides out x i) (onSide out i) active).seen (!out)).property.1
    · have a := h (i+1) (by omega) (by omega)
      apply step_ge
      · omega
      · simp [onSide]
      · simp [sides,f,a.1]
      · simp [sides]
        have := a.2.2
        omega

/-- The protected block supplies exactly the inward
donor needed for a sweep, with a saturated counter. -/
theorem block_start {x : ℕ → Track α} (h : block out b n x) :
    support out b (x n) := by
  obtain ⟨m,_,v⟩ := h n le_rfl (Nat.lt_add_of_pos_right (by decide))
  exact ⟨m,le_antisymm ((x n).seen (!out)).property.2 (by omega)⟩

end
end Gacs.Paper.Thirteen
