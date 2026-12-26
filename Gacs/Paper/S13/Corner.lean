module

public import Gacs.Paper.S13.Multi

/-! Boundary checks before applying 13.12 and 13.14.
These are local records and missing neighbors. Whether
such records are realized by an undamaged history is
a separate question. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable (s : Level)

def young (far : Bool) : Cell s :=
  {jointCell s false with
    kind := .channel false
    addr := ⟨if far then -3 else -2, by
      have := (stages s).1
      rw [Set.mem_Ico]; split <;> omega⟩
    age := ⟨if far then 0 else 1,by
      have := stages s
      split <;> omega⟩}

/-- The radius-one hypotheses allow two channel
cells aged zero and one, with consecutive left arm
addresses and a common work period. -/
theorem young_pair :
    valid (young s true) ∧ valid (young s false) ∧
    siblings (young s true) (young s false) true := by
  have q := (stages s).1
  refine ⟨?_,?_,?_,?_,Or.inl ⟨Or.inr ⟨?_,?_⟩,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [young,jointCell,valid,Twelve.legal,Kind.live,arm,usual,layer,gAgree,growthLink,
    sign,ahead,centerDist,center]
  all_goals try omega
  rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; omega

/-- The outer of the two is exposed toward a missing
left sibling. The inward neighbor is not an endcell
and is protected on that side when the outer one dies.
The two age clauses alone therefore do not prove the
unrestricted local inference in Lemma 13.12. -/
theorem at_one :
    ¬legitimate (young s true) false ∧
    ¬endCell false (young s false).toHead ∧
    legitimate (young s false) false := by
  obtain ⟨q,h,_⟩ := stages s
  refine ⟨?_,?_,?_⟩
  · simp [legitimate,young,expanding,extension,growth,Kind.extension]
  · have m : (-2:ℤ) % s.Q = (s.Q:ℤ)-2 := by
      calc
        _ = (-2+(s.Q:ℤ)) % (s.Q:ℤ) := by rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod]
        _ = _ := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    simp only [endCell,index,endAddr,young,Bool.false_eq_true,ite_false,m]
    omega
  · exact Or.inr (Or.inl ⟨Or.inl rfl,by
      simp [young,expanding,Kind.extension,extension]; exact Or.inl h⟩)

def late (outer : Bool) : Cell s :=
  {jointCell s true with
    addr := ⟨if outer then (s.Q:ℤ)+1 else s.Q, by
      have := (stages s).1
      rw [Set.mem_Ico]; split <;> omega⟩
    age := ⟨if outer then s.stop else s.stop+1,by
      have := stages s
      split <;> omega⟩}

/-- If a growth endcell is protected in either
direction after expansion, the first two right-growth
positions can be siblings and both outside edges
legitimate. Neither is a member. -/
theorem at_stop :
    valid (late s false) ∧ valid (late s true) ∧
    siblings (late s false) (late s true) true ∧
    legitimate (late s false) false ∧ legitimate (late s true) true := by
  have q := (stages s).1
  have z := (stages s).2.2.2.2.1
  refine ⟨?_,?_,⟨?_,?_,Or.inl ⟨Or.inl ⟨?_,?_⟩,?_,?_,?_,?_⟩,rfl,?_⟩,
    Or.inr (Or.inr (Or.inl ⟨⟨true,rfl⟩,?_,?_⟩)),
    Or.inr (Or.inl ⟨Or.inr rfl,?_⟩)⟩
  all_goals simp [late,jointCell,valid,Twelve.legal,Kind.live,arm,usual,layer,gAgree,growthLink,
    sign,ahead,centerDist,center,index,endCell,endAddr,expanding,Kind.extension,growth,z]
  all_goals try omega
  rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; omega

end
end Gacs.Paper.Thirteen
