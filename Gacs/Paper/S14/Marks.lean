module

public import Gacs.Paper.S14.Shear

/-! Generate the two positive pointers on the age
drop from an initially blank Frozen projection.
Both the printed and the corrected versions agree
on these reads. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable (s : Level) (p : ℤ → Pin) (w : Counter coolTime)

/-- Either Freeze rule on the focal cell at
the discrepancy immediately writes the rightward
mark, with no assumption on earlier marks. -/
theorem drop_one :
    freeze (sample s p 0) w = (mark true,loaded coolTime) ∧
    signedFreeze (sample s p 0) w = (mark true,loaded coolTime) := by
  obtain ⟨e,h⟩ := slope_fault s p
  exact ⟨freezes_here _ _ true e (fun _ => h),by simp [signedFreeze,e,h,thaw]⟩

/-- Sites immediately behind the discrepancy
have siblings on both sides. -/
theorem both_links (i : ℤ) (k : -3 ≤ i ∧ i ≤ -1) (j : Bool) :
    paired (sample s p i) j := by
  cases j
  · exact (slope_link _ _ i (by omega)).1
  · have e := (slope_link s p (i+1) (by omega)).1.2
    change siblings (slope s p (i+1)) (slope s p (i+1-1)) false at e
    rw [add_sub_cancel_right] at e
    exact ⟨rfl,swap _ _ _ e⟩

def unwritten (_ : ℤ) : Pin := blank

/-- At the first call the two cells immediately
behind the first mark retain the blank field in
both versions of the rule. -/
theorem behind_blank (i : ℤ) (k : -3 ≤ i ∧ i ≤ -1) :
    (freeze (sample s unwritten i) w).1 = blank ∧
    (signedFreeze (sample s unwritten i) w).1 = blank := by
  have b : ¬ running blank := by unfold running blank; decide
  have e : ∀ j, ¬exposed (sample s unwritten i) j :=
    fun j h => h.2.1 (both_links _ _ i k j)
  rw [same_mark _ _ (fun _ l => False.elim (b l)) (fun l => False.elim (b l)),freeze_propagates _ _ e]
  change (freezeRaw blank blank blank w).1 = blank ∧ _
  have t : (freezeRaw blank blank blank w).1 = blank := by
    simp [freezeRaw,thaw,fromSide,b]
  exact ⟨t,t⟩

def markTwo : Pin := ⟨2,by decide⟩

/-- On the second call, the cell behind the
discrepancy copies the one and adds one. The two
directions are genuine siblings. -/
theorem behind_two (x : p 0 = mark true) (z : p (-2) = blank) :
    freeze (sample s p (-1)) w = (markTwo,loaded coolTime) ∧
    signedFreeze (sample s p (-1)) w = (markTwo,loaded coolTime) := by
  let u := sample s p (-1)
  have a : (u.side true).frozen = mark true := x
  have d : (u.side false).frozen = blank := z
  have h : ∀ j, ¬exposed u j := fun j l => l.2.1 (both_links _ _ _ (by decide) j)
  have b : ¬running blank := by unfold running blank; decide
  have k : running (mark true) := by unfold running mark; decide
  have g : ∀ j, running (u.side j).frozen → paired u j ∧ points (u.side j).frozen j := by
    intro j t
    refine ⟨both_links _ _ _ (by decide) j,?_⟩
    cases j
    · exact False.elim (b (d ▸ t))
    · rw [a]; unfold points mark; decide
  rw [same_mark u w g (fun l => False.elim (b (d ▸ l))),freeze_propagates _ _ h]
  simp only [a,d]
  simp [freezeRaw,fromSide,b,k,thaw]
  rfl

end
end Gacs.Paper.Fourteen
