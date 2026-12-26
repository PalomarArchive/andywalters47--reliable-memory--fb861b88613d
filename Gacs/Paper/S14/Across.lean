module

public import Gacs.Paper.S14.Stuck

/-! Two further issues for the 15.14 application.
The written neighbor test need not even be a
horizontal link, and the delayed reset is longer
than the advertised inspection interval. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level)

def edgeAddr (i : ℕ) : Address s :=
  ⟨(i:ℤ)%s.Q,by
    have p := (stages s).1
    rw [Set.mem_Ico]
    have l := Int.emod_nonneg (i:ℤ) (by omega : (s.Q:ℤ) ≠ 0)
    have m := Int.emod_lt_of_pos (i:ℤ) (by omega : (0:ℤ) < s.Q)
    omega⟩

def atBoundary (i : ℕ) : Cell s :=
  {icy s 0 0 with addr := edgeAddr s i
                  frozen := if i = 0 then mark true else blank}

def otherColony : Ten.Input (Cell s) :=
  ⟨atBoundary s (s.Q-1),fun j => atBoundary s (if j then 0 else s.Q-2),fun _ => true⟩

/-- Each of the test inputs is a valid member
with the specified position and age zero. -/
theorem boundary_data (i : ℕ) (q : i < s.Q) :
    valid (atBoundary s i) ∧ (atBoundary s i).addr.val = i ∧
      (atBoundary s i).age.val = 0 := by
  have g : (atBoundary s i).addr.val = i :=
    Int.emod_eq_of_lt (by omega) (by omega)
  refine ⟨⟨?_,fun _ _ => rfl⟩,g,rfl⟩
  change innerAddr s (atBoundary s i).addr.val
  rw [g]
  exact ⟨by omega,by omega⟩

/-- Two aligned colonies meet. The last member
has a sibling on the left and a legitimate right
edge, with no sibling on the right. -/
theorem over_end :
    (∀ j, ¬exposed (otherColony s) j) ∧ ¬paired (otherColony s) true := by
  have q := (stages s).1
  let u := otherColony s
  have l : (u.side false).addr.val = ((s.Q-2:ℕ):ℤ) :=
    (boundary_data s (s.Q-2) (by omega)).2.1
  have m : u.center.addr.val = ((s.Q-1:ℕ):ℤ) := (boundary_data s _ (by omega)).2.1
  have r : (u.side true).addr.val = (0:ℤ) := (boundary_data s 0 (by omega)).2.1
  have a : paired u false := by
    have e : (u.side false).addr.val = u.center.addr.val + sign false := by
      simp [sign,l,m]; omega
    refine ⟨rfl,⟨?_,?_⟩,⟨?_,?_⟩,Or.inl ⟨age_link _ _ _ rfl e,e,?_,?_,?_⟩,rfl,?_⟩
    all_goals simp [u,otherColony,atBoundary,icy,jointCell,growthLink,gAgree]
  have p : endCell true u.center.toHead := by
    unfold endCell index
    rw [m,Int.emod_eq_of_lt (by omega) (by omega)]
    simp [endAddr]; omega
  refine ⟨?_,?_⟩
  · intro j h
    cases j
    · exact h.2.1 a
    · exact h.2.2 (Or.inl ⟨rfl,p⟩)
  · intro h
    rcases h.2.2.2.1 with g|g
    · have b : (u.side true).addr.val = u.center.addr.val + sign true := g.2.1
      rw [m,r] at b
      simp [sign] at b
      omega
    · have f := g.2
      simp [straddle,cutPair,otherColony,atBoundary,icy,germ] at f
      have z := stages s
      omega

/-- The next mark has magnitude two and is
copied across a colony boundary with no sibling.
A sign test alone would still permit the copy. -/
theorem copied_across (w : Counter coolTime) :
    (freeze (otherColony s) w).1.val = 2 ∧
      ¬paired (otherColony s) true := by
  have q := (stages s).1
  refine ⟨?_,(over_end s).2⟩
  rw [freeze_propagates _ _ (over_end s).1]
  have z : (atBoundary s (s.Q-2)).frozen = blank := by
    simp [atBoundary,show s.Q-2 ≠ 0 by omega]
  change (freezeRaw (atBoundary s (s.Q-2)).frozen _ (mark true) w).1.val = 2
  rw [z]
  exact (from_right _ _ _ w (by unfold running blank; decide) (by unfold running mark; decide)).1

/-- A saturated pointer with silent neighbors
persists at every call up to and including the
entire advertised 2 heal-span interval. -/
theorem clear_slow (x : Pin) (n : ℕ) (h : n < 2*healSpan) :
    freezeRaw blank x blank (continuous coolTime n) = (x,continuous coolTime (n+1)) := by
  have g : n+1 < coolTime := by norm_num [coolTime,healSpan,delta] at h ⊢; omega
  have b := (first_action (Nat.lt_of_succ_lt g)).not.mpr g.ne
  simp [freezeRaw,fromSide,show ¬running blank by unfold running blank; decide,thaw,b,continuous]

end
end Gacs.Paper.Fourteen
