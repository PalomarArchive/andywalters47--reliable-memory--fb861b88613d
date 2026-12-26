module

public import Gacs.Paper.S14.Prior

/-! Check the adjacent inner member at the first two
observations as well. This explains the temporary
loss of a domain in 14.15. It does not imply a missed
deadline in 17.2. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable (s : Level) (p : ℤ → Pin) (w t : ℤ → Counter coolTime)

/-- The cell at the center is flanked by
ordinary equal-age siblings. -/
theorem zero_center (j : Bool) : paired (sample s p 2) j := by
  have e : (slope s p (2+sign j)).addr.val = (slope s p 2).addr.val + sign j := by
    have b : (slope s p (2+sign j)).addr.val = center s + (2+sign j-2) :=
      (icy_data s 0 _ (by cases j <;> decide)).1
    have c : (slope s p 2).addr.val = center s + (2-2) := (icy_data s 0 _ (by decide)).1
    rw [b,c]; ring
  have a : (slope s p 2).age = (slope s p (2+sign j)).age := by cases j <;> rfl
  refine ⟨rfl,⟨?_,?_⟩,⟨?_,?_⟩,Or.inl ⟨age_link _ _ _ a e,e,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [sample,atBody,slope,lowMember,icy,jointCell,growthLink,gAgree]

/-- On the second read the inner neighbor at
site one cannot adjust its age. On one side the
offset vanishes and on the other the required rear
mark is still zero. -/
theorem inner_stands (d : Bool → Depth) :
    healSync (sample s (firstPins s w) 1) d = slope s (firstPins s w) 1 := by
  let u := sample s (firstPins s w) 1
  have k : ∀ j, ¬exposed (sample s unwritten 2) j :=
    fun j b => b.2.1 (zero_center s unwritten j)
  have e : (u.side true).frozen = blank := by
    change (freeze (sample s unwritten 2) (w 2)).1 = blank
    rw [freeze_propagates _ _ k]
    change (freezeRaw blank blank blank _).1 = blank
    simp [freezeRaw,thaw,fromSide,show ¬running blank by unfold running blank; decide]
  have h : ∀ j, ¬syncRequest u d j := by
    intro j a
    cases j
    · have f := a.2.1
      simp [e,blank] at f
    · exact a.2.2.2.1 ((offset_zero _ _).mpr rfl)
  change healSync u d = u.center
  simp [healSync,syncAge,h]

/-- Assemble the disputed last read from the
two earlier Freeze actions and the latest
Watch-depth. The resulting broken link is between
two live members. -/
theorem mark_break (d b : Bool → Depth) (k : Depth) :
    let first := firstPins s w
    let second := secondPins s w t
    let newDepth := watch
      (paired (sample s first 0) false ∧ ¬endCell false (slope s first 0).toHead) k
    let x := healSync (sample s second 0) (Function.update d false newDepth)
    let y := healSync (sample s second (-1)) b
    siblings (slope s second 0) (slope s second (-1)) false ∧
    ¬siblings x y false ∧ x.age.val = 0 ∧ y.age.val = 1 ∧
    x.kind = .member ∧ y.kind = .member := by
  obtain ⟨_,_,a,c⟩ := prepared_drop s w t
  have g := shear_breaks s (secondPins s w t) (Function.update d false
    (watch (paired (sample s (firstPins s w) 0) false ∧
      ¬endCell false (slope s (firstPins s w) 0).toHead) k)) b
    (by rw [a]; unfold mark; decide) (by rw [c]; unfold markTwo; decide)
    (by rw [Function.update_self]; exact rear_seen _ _ _)
  exact ⟨g.1,g.2.2.2.2.2.2.2,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.1,g.2.2.2.1⟩

end
end Gacs.Paper.Fourteen
