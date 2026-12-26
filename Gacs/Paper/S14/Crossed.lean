module

public import Gacs.Paper.S14.Opposite

/-! The two individual no-break checks can both
pass while the joint output breaks the sibling link.
This is a local simultaneous read, not a reachability
statement for the entire medium. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level) (d b : Bool → Depth)

/-- The two applied requests preserve the
old sibling link when each clock is changed
alone. Applied together the link fails. -/
theorem crossed (l : 1 < (d false).val) (m : 1 < (b false).val) :
    let x := crest s 0
    let y := crest s (-1)
    let a := healSync (crestView s 0) d
    let c := healSync (crestView s (-1)) b
    siblings x y false ∧ siblings a y false ∧ siblings x c false ∧
    ¬siblings a c false ∧ shiftAge x a = -1 ∧ shiftAge y c = 1 := by
  let x := crest s 0
  let y := crest s (-1)
  let a := healSync (crestView s 0) d
  let c := healSync (crestView s (-1)) b
  obtain ⟨_,_,p,q⟩ := crest_moves s d b l m
  have f := stages s
  have u : x.age.val = 1 := rfl
  have v : y.age.val = 0 := rfl
  have r : a.age.val = 0 := congrArg Fin.val p
  have t : c.age.val = 1 := congrArg Fin.val q
  have e : ordinaryPair x y false := (crest_pair s).1
  have one : inPlace x x := ⟨rfl,rfl,rfl,by omega⟩
  have two : inPlace y y := ⟨rfl,rfl,rfl,by omega⟩
  have three : inPlace x a := ⟨rfl,rfl,rfl,by omega⟩
  have four : inPlace y c := ⟨rfl,rfl,rfl,by omega⟩
  refine ⟨(crest_pair s).2,?_,?_,?_,?_,?_⟩
  · rw [glue_iff e three two,Set.mem_Icc]; unfold shiftAge; omega
  · rw [glue_iff e one four,Set.mem_Icc]; unfold shiftAge; omega
  · rw [glue_iff e three four,Set.mem_Icc]; unfold shiftAge; omega
  · change shiftAge x a = -1; unfold shiftAge; omega
  · change shiftAge y c = 1; unfold shiftAge; omega

/-- The stored depths required by the example
are attainable by Watch-depth on these very
addresses and ages, using any prior readings. -/
theorem crest_support (i : ℤ) (h : i = 0 ∨ i = -1) (k : Depth) :
    1 < (watch (paired (crestView s i) false ∧ ¬endCell false (crest s i).toHead) k).val := by
  have p := (stages s).1
  have m : (crest s i).addr.val = center s + (i-2) :=
    (slope_data s crestPin i (by omega)).2.1
  have t : ¬endCell false (crest s i).toHead := by
    unfold endCell index
    rw [m]
    unfold center
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp [endAddr]; omega
  refine (watch_iff (k := 0) _ _ (by decide)).mpr ⟨⟨?_,t⟩,k.property.1⟩
  rcases h with rfl|rfl
  · exact ⟨rfl,(crest_pair s).2⟩
  have y : (crest s (-2)).addr.val = (crest s (-1)).addr.val + sign false := by
    change (slope s crestPin (-2)).addr.val = (slope s crestPin (-1)).addr.val + sign false
    rw [(slope_data _ _ _ (by decide)).2.1,(slope_data _ _ _ (by decide)).2.1]
    simp [sign]; ring
  refine ⟨rfl,⟨?_,?_⟩,⟨?_,?_⟩,Or.inl ⟨age_link _ _ _ rfl y,y,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [crestView,atBody,crest,slope,lowMember,icy,jointCell,growthLink,gAgree]

end
end Gacs.Paper.Fourteen
