module

public import Gacs.Paper.S15.GermRead

/-! The parent test of D14.5 at and across
colony boundaries. Equal distances across
index zero may leave no strict winner. The
separate directions test handles that case
for properly issued germ proposals. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {u : Input (Actor s)} {x : Cell s}
    {can : Bool → Kind → Prop}

/-- If a target is the last address,
both possible explanations make the left
neighbor strictly closer to the center of
its own colony. -/
theorem right_end_parent (l : explains u x can false)
    (r : explains u x can true) (k : index x.toHead = (s.Q:ℤ)-1) :
    Fourteen.parent u x can false := by
  have m := linked_mod (explained _ _ _ _ l).1
  have n := linked_mod (explained _ _ _ _ r).1
  have p := (stages s).1
  rw [k] at m n
  simp only [sign,Bool.false_eq_true,ite_false,ite_true,sub_add_cancel,Int.emod_self] at m n
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at m
  refine ⟨l,fun _ => ?_⟩
  have h : index x.toHead ≠ center s := by unfold center; omega
  rw [nearer,ite_eq_right h]
  simp only [distance,Bool.not_false,m,n,center]
  rw [abs_of_nonneg (by omega),abs_of_nonpos (by omega)]
  omega

/-- Some possible parent is selected
unless both neighbors explain the same
output and the recipient is the first
address in its colony. -/
theorem parent_or_first (e : ∃ j, explains u x can j) :
    (∃ j, Fourteen.parent u x can j) ∨
      (index x.toHead = 0 ∧ explains u x can false ∧ explains u x can true) := by
  by_cases l : explains u x can false
  · by_cases r : explains u x can true
    · obtain ⟨p,q⟩ := (located 0 x.toHead).1
      by_cases k : index x.toHead = 0
      · exact Or.inr ⟨k,l,r⟩
      by_cases b : index x.toHead = (s.Q:ℤ)-1
      · exact Or.inl ⟨_,right_end_parent l r b⟩
      exact Or.inl ⟨_,inner_choice u x can l r (by omega) (by omega)⟩
    exact Or.inl ⟨_,sole_parent _ _ _ _ l r⟩
  obtain ⟨j,h⟩ := e
  cases j
  · exact False.elim (l h)
  exact Or.inl ⟨_,sole_parent _ _ _ _ h l⟩

/-- In particular, any failure of the germ
case forces a specific conflicting pair of
wishes. At least one of them did not point in
the direction required by 14.14 at its
current address. -/
theorem parent_or_stale (e : ∃ j, explains u x (germCall u) j) :
    (∃ j, Fourteen.parent u x (germCall u) j) ∨
      (index x.toHead = 0 ∧
        (∀ j, explains u x (germCall u) j) ∧
        ∃ j, ¬ commissioned u j) := by
  rcases parent_or_first e with p|⟨i,l,r⟩
  · exact Or.inl p
  refine Or.inr ⟨i,by rintro (_|_) <;> assumption,?_⟩
  by_contra! h
  exact one_direction u x false l r (h _) (h _)

end
end Gacs.Paper.Fifteen
