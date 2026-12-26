module

public import Gacs.Paper.S14.Stationary

/-! The local age order in (13.2), Algorithm 14.23,
and the last sentence of the proof of Lemma 14.19.
Place the decreasing triple 1,1,0 of Example 14.15
strictly on the left of the colony center. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable (s : Level)

def early (b : Bool) : Age s :=
  ⟨if b then 1 else 0,by have := stages s; split <;> omega⟩

def lowMember (i : ℤ) (f : Pin) : Cell s :=
  {icy s 0 (i-2) with age := early s (decide (i ≤ 0)),frozen := f}

def slope (p : ℤ → Pin) (i : ℤ) := lowMember s i (p i)

def sample (p : ℤ → Pin) (i : ℤ) := atBody (slope s p) i

variable (p : ℤ → Pin)

/-- All nearby positions carry consecutive legal
member addresses left of the colony center. Age
drops from one to zero between sites zero and one. -/
theorem slope_data (i : ℤ) (d : -5 ≤ i ∧ i ≤ 1) :
    valid (slope s p i) ∧
    (slope s p i).addr.val = center s + (i-2) ∧
    centerDist (slope s p i) = 2-i ∧
    (slope s p i).age.val = if i ≤ 0 then 1 else 0 := by
  have a : (slope s p i).addr.val = center s + (i-2) :=
    (icy_data s 0 (i-2) (by omega)).1
  have b : innerAddr s (slope s p i).addr.val :=
    (icy_data s 0 (i-2) (by omega)).2.2.1
  refine ⟨⟨b,fun _ _ => rfl⟩,a,?_,?_⟩
  · unfold centerDist
    rw [a,add_sub_cancel_left,abs_of_nonpos (by omega)]
    omega
  · simp [slope,lowMember,early]

/-- The three preceding links really are
siblings with true adjacency and the nearer
end toward the right. -/
theorem slope_link (i : ℤ) (d : -4 ≤ i ∧ i ≤ 0) :
    paired (sample s p i) false ∧ ahead (slope s p i) (slope s p (i-1)) := by
  obtain ⟨_,a,h,g⟩ := slope_data s p i (by omega)
  obtain ⟨_,b,k,l⟩ := slope_data s p (i-1) (by omega)
  have y : (slope s p (i-1)).addr.val = (slope s p i).addr.val + sign false := by
    rw [b,a]; simp [sign]; omega
  have e : (slope s p i).age = (slope s p (i-1)).age := by
    apply Fin.ext; rw [g,l]; split_ifs <;> omega
  refine ⟨?_,by unfold ahead; omega⟩
  change (true = true) ∧ siblings (slope s p i) (slope s p (i-1)) false
  refine ⟨rfl,⟨?_,?_⟩,⟨?_,?_⟩,Or.inl ⟨age_link _ _ _ e y,y,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [slope,lowMember,icy,jointCell,growthLink,gAgree]

/-- An age-zero neighbor closer to the center
than an age-one cell violates the order, including
the possible exceptional boundary case. -/
theorem wrong_order (x y : Cell s) (e : ahead x y)
    (b : x.age.val = 0) (g : y.age.val = 1) : ¬consistentTime x y := by
  have h := stages s
  unfold ahead at e
  simp only [consistentTime,common,straddle,ahead,layer,cutPair,b,g]
  omega

/-- The focal site has a right discrepancy and
a left sibling. This is an actual exposure under
the conjunction reading of Definition 13.6. -/
theorem slope_fault :
    discrepancy (sample s p 0) true ∧ ¬discrepancy (sample s p 0) false := by
  have q := (stages s).1
  obtain ⟨_,b,r,_⟩ := slope_data s p 0 (by decide)
  obtain ⟨_,_,t,_⟩ := slope_data s p 1 (by decide)
  have o : ¬consistentTime (slope s p 1) (slope s p 0) :=
    wrong_order s _ _ (by unfold ahead; omega) rfl rfl
  have f : ¬consistentTime (sample s p 0).center ((sample s p 0).side true) := by
    change ¬consistentTime (slope s p 0) (slope s p 1)
    simpa only [consistentTime,common,straddle,or_comm] using o
  refine ⟨⟨?_,f⟩,fun h => h.1.2.1 (slope_link s p _ (by decide)).1⟩
  rw [member_exposed _ _ rfl]
  refine ⟨fun h => f (link_facts _ _ _ h.2).1,?_⟩
  change (slope s p 0).addr.val % (s.Q:ℤ) ≠ endAddr s true
  rw [b]
  unfold center endAddr
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp; omega

end
end Gacs.Paper.Fourteen
