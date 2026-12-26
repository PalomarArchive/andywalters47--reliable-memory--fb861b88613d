module

public import Gacs.Paper.S13.Watch

/-! The first two cells across the rightward boundary
at the first growth age. The left depth at the second
cell is exactly one, despite its left sibling. #4062. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable (s : Level)

def jointCell (outer : Bool) : Cell s where
  kind := if outer then .growth true else .member
  addr := ⟨if outer then s.Q else (s.Q:ℤ)-1,by
    have := (stages s).1
    rw [Set.mem_Ico]
    split <;> omega⟩
  age := ⟨s.growing+1,by have := stages s; omega⟩
  color := false
  doomed := false
  growing := id
  creating := fun _ => false
  size := ⟨0,by omega⟩
  dominant := false
  stageStart := ⟨0,by have := stages s; omega⟩
  stageEnd := ⟨0,by have := stages s; omega⟩
  frozen := ⟨0,by decide⟩

def backward (i : ℕ) := jointCell s (decide (i = 0))

/-- Both records satisfy the address restrictions
and the no-growth-while-doomed requirement. The outer
record is in a growth interval. -/
theorem correct_pair :
    valid (jointCell s false) ∧ valid (jointCell s true) ∧
      expanding (jointCell s true).toHead := by
  have e := stages s
  constructor
  · simp [valid,jointCell,Twelve.legal,innerAddr]; omega
  constructor
  · simp [valid,jointCell,Twelve.legal,usual,arm]; omega
  · simp only [expanding,jointCell,ite_true,reduceCtorEq,ite_false]
    exact ⟨⟨true,Or.inr rfl⟩,Or.inr ⟨by omega,by omega⟩⟩

/-- The member at Q−1 is closer to the center,
and the two cells are siblings in both directions. -/
theorem across :
    siblings (jointCell s false) (jointCell s true) true ∧
    siblings (jointCell s true) (jointCell s false) false := by
  have e := (stages s).1
  have a : ahead (jointCell s false) (jointCell s true) := by
    simp only [ahead,centerDist,center,jointCell,ite_true,Bool.false_eq_true,ite_false]
    rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
    omega
  have p : siblings (jointCell s false) (jointCell s true) true := by
    refine ⟨by simp [jointCell,Kind.live],by simp [jointCell,Kind.live],
      Or.inl ⟨Or.inl ⟨a,?_⟩,?_,?_,?_,?_⟩,rfl,?_⟩
    all_goals simp [jointCell,layer,sign,growthLink,gAgree]
  exact ⟨p,swap _ _ _ p⟩

/-- The actual within-colony depth to the left is one
at the first growth cell, so the printed depth test
cannot witness its existing sibling. -/
theorem lost_boundary :
    siblings (backward s 0) (backward s 1) false ∧
    lengthFrom (siblingsIn (backward s) false) 0 s.Q = 1 := by
  refine ⟨(across s).2,?_⟩
  rw [shallow_test]
  right
  simp [endCell,index,endAddr,backward,jointCell]

end
end Gacs.Paper.Thirteen
