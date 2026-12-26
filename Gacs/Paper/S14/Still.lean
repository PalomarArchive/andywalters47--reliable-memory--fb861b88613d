module

public import Gacs.Paper.S14.Ramp

/-! A neighborhood in a member colony with only
the Frozen track disturbed. In the test window the
age cannot increase by any March action. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable (s : Level) (n : ℕ) (i : ℤ)

def icyAddr : Address s :=
  if h : center s+i ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)) then
    ⟨center s+i,h⟩
  else centerAddress s

def icy : Cell s :=
  {jointCell s false with
    growing := fun _ => false
    addr := icyAddr s i
    age := (germ (jointCell s false).toHead).age
    frozen := ramp n i}

def ice : Input (Cell s) :=
  ⟨icy s n i,fun j => icy s n (i+sign j),fun _ => true⟩

/-- Throughout an interval larger than the
15.14 search region, the addresses are consecutive
legal member addresses and every age is zero. -/
theorem icy_data (h : -87 ≤ i ∧ i ≤ 87) :
    (icy s n i).addr.val = center s+i ∧ (icy s n i).age.val = 0 ∧
      valid (icy s n i) := by
  have b := (stages s).1
  have y : center s+i ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)) := by
    rw [Set.mem_Ico]; unfold center; omega
  have g : (icy s n i).addr.val = center s+i := by simp [icy,icyAddr,y]
  refine ⟨g,rfl,?_,fun _ _ => rfl⟩
  change innerAddr s (icy s n i).addr.val
  rw [g]
  unfold innerAddr center
  omega

/-- All of the adjacent germ-free member pairs
in the inner window satisfy the actual sibling test. -/
theorem ice_pair (h : -86 ≤ i ∧ i ≤ 86) (j : Bool) :
    paired (ice s n i) j := by
  have e := (icy_data s n i (by omega)).1
  have m := (icy_data s n (i+sign j) (by cases j <;> simp [sign]; all_goals omega)).1
  have a : (icy s n (i+sign j)).addr.val = (icy s n i).addr.val + sign j := by
    rw [e,m]; ring
  refine ⟨rfl,⟨?_,?_⟩,⟨?_,?_⟩,Or.inl ⟨age_link _ _ j rfl a,a,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [ice,icy,jointCell,growthLink,gAgree]

/-- Every noncentral cell here has a neighbor
strictly closer to the center that is its sibling. -/
theorem inward_near (h : -86 ≤ i ∧ i ≤ 86) (m : i ≠ 0) :
    ∃ j, ahead ((ice s n i).side j) (ice s n i).center := by
  let j := decide (i < 0)
  refine ⟨j,?_⟩
  have e := (icy_data s n i (by omega)).1
  have a := (icy_data s n (i+sign j) (by cases j <;> simp [sign]; all_goals omega)).1
  change |(icy s n (i+sign j)).addr.val-center s| <
    |(icy s n i).addr.val-center s|
  rw [a,e,add_sub_cancel_left,add_sub_cancel_left]
  rcases lt_or_gt_of_ne m with y|y
  · simp only [j,decide_eq_true y,sign,ite_true]
    rw [abs_of_nonpos (by omega),abs_of_nonpos y.le]; omega
  · simp only [j,decide_eq_false (not_lt_of_ge y.le),sign,Bool.false_eq_true,ite_false]
    rw [abs_of_nonneg (by omega),abs_of_nonneg y.le]; omega

end
end Gacs.Paper.Fourteen
