module

public import Gacs.Paper.S14.Glue

/-! A separate case of the p.142 simultaneous
argument. Consecutive positive marks point in
one direction. Their proposed age motions can
still have opposite signs. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable (s : Level)

def crestPin (i : ℤ) : Pin :=
  if i = 0 then mark true else if i = -1 then markTwo
  else if i = -2 then ⟨3,by decide⟩ else blank

def crest (i : ℤ) :=
  {slope s crestPin i with age := early s (decide (i = 0))}

def crestView (i : ℤ) := atBody (crest s) i

/-- The adjacent ages 0,1 with the nearer
one on the right are true siblings, including
the additional member constraints. -/
theorem crest_pair :
    ordinaryPair (crest s 0) (crest s (-1)) false ∧
    siblings (crest s 0) (crest s (-1)) false := by
  have p := stages s
  have k : ahead (crest s 0) (crest s (-1)) :=
    (slope_link s crestPin 0 (by decide)).2
  have a := (slope_link s crestPin 0 (by decide)).1.2
  have t : (crest s (-1)).addr.val = (crest s 0).addr.val + sign false := by
    change (slope s crestPin (-1)).addr.val = (slope s crestPin 0).addr.val + sign false
    rw [(slope_data _ _ _ (by decide)).2.1,(slope_data _ _ _ (by decide)).2.1]
    simp [sign]; ring
  have z : sameWork (crest s 0) (crest s (-1)) false := by
    refine ⟨Or.inl ⟨k,?_⟩,t,?_,?_,?_⟩
    · exact ⟨show 0 ≤ (1:ℕ) by decide,le_rfl⟩
    all_goals simp [growthLink,crest,slope,lowMember,icy,jointCell]
  refine ⟨⟨rfl,rfl,k,z,rfl,?_,?_⟩,a.1,a.2.1,Or.inl z,rfl,?_⟩
  · change 1 < s.U-1; omega
  · change 0 < s.U-1; omega
  · simp [gAgree,crest,slope,lowMember,icy,jointCell]

/-- For the profile 0,0,1,0 at increasing
addresses with marks 3,2,1 on the first three,
the two operative requests point right. The
middle ages change in opposite directions. -/
theorem crest_moves (d b : Bool → Depth) (l : 1 < (d false).val)
    (m : 1 < (b false).val) :
    let x := crestView s 0
    let y := crestView s (-1)
    syncRequest x d true ∧ syncRequest y b true ∧
    (healSync x d).age = early s false ∧ (healSync y b).age = early s true := by
  have a := stages s
  have t : offset (early s false) (early s true) = 1 := by
    rw [direct_offset _ _ (by simp [early]) (by simp [early]; omega)]
    simp [early]
  have z : offset (early s true) (early s false) = -1 := (unit_drop s crestPin).1
  have k : syncRequest (crestView s 0) d true := by
    refine ⟨show 0 < (1:ℤ) by decide,show 0 < (2:ℤ)*1 by decide,l,?_⟩
    change offset (early s true) (early s false) ≠ 0 ∧
      0 ≤ offset (early s true) (early s false) * offset (early s true) (early s false)
    rw [z]; decide
  have g : syncRequest (crestView s (-1)) b true := by
    refine ⟨show 0 < (2:ℤ) by decide,show 0 < (3:ℤ)*2 by decide,m,?_⟩
    change offset (early s false) (early s true) ≠ 0 ∧
      0 ≤ offset (early s false) (early s true) * offset (early s false) (early s false)
    rw [t,(offset_zero _ _).mpr rfl]; decide
  refine ⟨k,g,?_,?_⟩
  · rw [selected_sync _ _ _ k]
    change adjust (early s true) (offset (early s true) (early s false)) = _
    rw [z,step_to_zero]
  · rw [selected_sync _ _ _ g]
    change adjust (early s false) (offset (early s false) (early s true)) = _
    rw [t,step_to_one]

end
end Gacs.Paper.Fourteen
