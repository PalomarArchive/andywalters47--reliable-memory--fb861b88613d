module

public import Gacs.Paper.S14.Marks

/-! Three clean observations of the age defect. The
stored rear depth needed on the third observation is
derived from the second observation's actual link. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable (s : Level)

def firstPins (w : ℤ → Counter coolTime) (i : ℤ) :=
  (freeze (sample s unwritten i) (w i)).1

def secondPins (w t : ℤ → Counter coolTime) (i : ℤ) :=
  (freeze (sample s (firstPins s w) i) (t i)).1

variable (w t : ℤ → Counter coolTime)

/-- From blanks the first two observed rows
give the marks needed for the shear argument,
irrespective of reset timers. -/
theorem prepared_drop :
    firstPins s w 0 = mark true ∧ firstPins s w (-1) = blank ∧
    secondPins s w t 0 = mark true ∧ secondPins s w t (-1) = markTwo := by
  have e : firstPins s w 0 = mark true := congrArg Prod.fst (drop_one _ _ _).1
  exact ⟨e,(behind_blank s _ _ (by decide)).1,congrArg Prod.fst (drop_one _ _ _).1,
    congrArg Prod.fst (behind_two s _ _ e (behind_blank s _ _ (by decide)).1).1⟩

/-- The measured rear link read by 14.23
is open after one Watch-depth update at the focal
cell, whatever the donor's old counter. -/
theorem rear_seen (p : ℤ → Pin) (d : Depth) :
    1 < (watch (paired (sample s p 0) false ∧ ¬endCell false (slope s p 0).toHead) d).val := by
  have h := (stages s).1
  have b := (slope_data s p 0 (by decide)).2.1
  have g : ¬endCell false (slope s p 0).toHead := by
    unfold endCell index
    rw [b]
    unfold center
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp [endAddr]; omega
  exact (watch_iff (k := 0) _ _ (by decide)).mpr
    ⟨⟨(slope_link _ _ _ (by decide)).1,g⟩,d.property.1⟩

/-- The first Heal-sync on any unmarked cell
does nothing, regardless of offsets or depth. -/
theorem sync_blank (i : ℤ) (d : Bool → Depth) :
    healSync (sample s unwritten i) d = slope s unwritten i := by
  have h : ∀ j, ¬syncRequest (sample s unwritten i) d j := by
    intro j b
    have q : points blank j := b.1
    cases j <;> simp [points,blank] at q
  change healSync _ d = (sample s unwritten i).center
  simp [healSync,syncAge,h]

/-- On the second observation the focal member
cannot move yet, because the rear mark is still
zero. The other direction fails the sign test. -/
theorem sync_first (d : Bool → Depth) :
    healSync (sample s (firstPins s w) 0) d = slope s (firstPins s w) 0 := by
  let a := sample s (firstPins s w) 0
  have y : a.center.frozen = mark true := (prepared_drop s w w).1
  have b : (a.side false).frozen = blank := (prepared_drop s w w).2.1
  have h : ∀ j, ¬syncRequest a d j := by
    rintro j ⟨m,l,_⟩
    cases j
    · simp [points,y,mark,sign] at m
    · simp [b,blank] at l
  change healSync a d = a.center
  simp [healSync,syncAge,h]

/-- The left sibling's age is unchanged at each
read while the three ages on its own ports are one. -/
theorem rear_stands (p : ℤ → Pin) (d : Bool → Depth) :
    healSync (sample s p (-1)) d = slope s p (-1) := by
  apply equal_ages
  intro j
  cases j <;> rfl

/-- On the first three synchronous observations
a fresh delay prevents any March write. -/
theorem three_marches (u : Input (Cell s)) (n : ℕ) (h : n < 3) :
    (march u (continuous p₁ n)).1 = u.center := by
  have t : n+1 < p₁ := by norm_num [p₁,p₀]; omega
  have l := (first_action (Nat.lt_of_succ_lt t)).not.mpr t.ne
  simp [march,l]

end
end Gacs.Paper.Fourteen
