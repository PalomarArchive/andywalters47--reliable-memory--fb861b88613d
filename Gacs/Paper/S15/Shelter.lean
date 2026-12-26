module

public import Gacs.Paper.S15.Young

/-! L15.5 p.148, L15.12 step 1.1 p.154.
Test the short centered germ exception on
the stated March and Purge projection. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level) (u : StageDate s) (θ : ℕ → ℤ → Counter p₁) {z : ℤ} {n : ℕ}

/-- Even the fastest possible March calls
cannot reach growth, change stage or leave
the protection ages in the tested interval. -/
theorem young_five (p : five z) (t : n ≤ 4*purgeCalls+1) :
    let x := marchFive s u θ n z
    x.age.val < s.stop ∧ ¬gGrowing x ∧ stageUpdate x = x := by
  obtain ⟨_,_,r,a,b,_,l⟩ := young_marks s u θ z p n
  obtain ⟨h,k,m⟩ := five_time s u
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · intro e
    have q := e.1
    rw [r,a] at q
    unfold fiveStart at q
    omega
  have f : (marchFive s u θ n z).age.val ≠ (marchFive s u θ n z).stageEnd.val := by omega
  simp [stageUpdate,f]

/-- For the whole interval the five
damaged sites have neither exposure nor
an enabled Purge guard. This uses the
actual protected edge exception from
L13.14(a), irrespective of stored depths. -/
theorem sheltered (p : five z) (t : n ≤ 4*purgeCalls+1) (seen : Bool → Depth) :
    let u := atBody (marchFive s u θ n) z
    (∀ j, ¬exposed u j) ∧ ¬purge u seen := by
  have no : ∀ j, ¬exposed (atBody (marchFive s u θ n) z) j := by
    intro j d
    by_cases k : five (z+sign j)
    · exact d.2.1 ⟨rfl,young_link s u θ z j p k n⟩
    obtain ⟨a,b,_⟩ := young_marks s u θ z p n
    refine d.2.2 (Or.inr (Or.inr (Or.inr ⟨a,?_,Or.inl (young_five s u θ p t).1⟩)))
    change outward (marchFive s u θ n z) j
    unfold five at p k
    cases j <;> simp [outward,sign,b] at k ⊢ <;> omega
  exact ⟨no,fun ⟨j,h⟩ => no j h.1⟩

/-- A high enough initial age meets the
p.154 lower age threshold, with λ = 3/2,
throughout this same interval. The other
running-gap hypotheses are separate. -/
theorem test_old (p : five z) (k L : ℕ) (h : k+9*L*p₂ ≤ u.start.val) :
    (marchFive s u θ n z).kind = .germ ∧
      k+9*L*p₂ < (marchFive s u θ n z).age.val := by
  obtain ⟨a,_,_,_,_,r,_⟩ := young_marks s u θ z p n
  exact ⟨a,by omega⟩

end
end Gacs.Paper.Fifteen
