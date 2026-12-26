module

public import Gacs.Paper.S15.TwoSites

/-! Projection at the two members of the
adjusted right edge. The adjacency tests
are determined by the common row. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (a : Age s) (n : ℕ) (i : ℤ)

def atFront := i.toNat*(2*p₂) ≤ n

/-- The right neighbor of each of these
two surviving members is always a sibling.
The left neighbor is missing precisely for
the current exposed front. -/
theorem exposed_at (h : endLive n i) (b : i ≤ 1) (j : Bool) :
    exposed (repairCells (endView a n i)) j ↔ j = false ∧ atFront n i := by
  rw [member_exposed (repairCells (endView a n i)) j (end_alive a n i h).2.1]
  have f := (end_index a n i h b j).1
  rw [end_pair _ _ _ h b]
  change ¬endLive n (i+sign j) ∧ ¬endCell j (endRow a n i).toHead ↔ _
  cases j <;> simp only [endLive,atFront,sign,not_false_eq_true,f,and_true,ite_true,
    Bool.false_eq_true,ite_false,true_and] at h ⊢ <;>
    norm_num [p₂,p₀,delta,healSpan] at h ⊢ <;> omega

/-- With the same observed row,
Decay acts on just the front site. -/
theorem being_exposed (h : endLive n i) (b : i ≤ 1) :
    (anyExposed (endView a n i) ↔ atFront n i) ∧
    (decayCall (endView a n i) ↔ atFront n i) := by
  have k : anyExposed (endView a n i) ↔ atFront n i := by
    simp [anyExposed,exposed_at a n i h b]
  exact ⟨k,by rw [decayCall,k]; simp [endView,atBody,endRow,b]⟩

/-- The inward depth in the guard of
Purge remains consistent with the printed
one-step recurrence reading the right
neighbor at capped depth. Purge is inactive. -/
theorem no_fast_death (h : endLive n i) (b : i ≤ 1) :
    let u := endView a n i
    u.center.depth true = watch
      (paired (repairCells u) true ∧ ¬endCell true u.center.toHead)
      ((u.side true).depth true) ∧ ¬purge (repairCells u) u.center.depth := by
  have d : endLive n (i+sign true) := by
    norm_num [endLive,p₂,p₀,delta,healSpan,sign] at h ⊢; omega
  have p := (end_pair a n i h b true).mpr d
  have m := (end_alive a n i h).2
  let u := endView a n i
  have k : ¬endCell true u.center.toHead := (end_index a n i h b true).1
  refine ⟨?_,?_⟩
  · rw [watch,ite_eq_left (And.intro p k)]
    rfl
  rintro ⟨j,l,r⟩
  have f := ((exposed_at _ _ _ h b j).mp l).1
  subst j
  change ((endRow a n i).depth true).val ≤ delta ∨
    (endRow a n i).kind ≠ .member ∨
    ((endRow a n i).doomed = true ∧ _) at r
  rcases r with t|t|⟨t,_⟩
  · change (count healSpan).val ≤ delta at t
    exact (by decide : ¬ (count healSpan).val ≤ delta) t
  · exact t m.1
  exact Bool.false_ne_true (m.2.symm.trans t)

/-- Control-decay retains the flag at
both sites. At the waiting one it reads
the larger Healing value immediately on
the left, not a second active exposure. -/
theorem front_control (h : endLive n i) (b : i ≤ 1) (w : Counter p₂) :
    let u := endView a n i
    (control u w).1 = u.center.healing ∧ (control u w).2.1 = true := by
  let u := endView a n i
  have l : u.center.decaying = true := by simp [u,endView,atBody,endRow,b]
  by_cases t : anyExposed u
  · exact ⟨(slow_decay u w t).1,(slow_decay u w t).2.1.mpr (Or.inl l)⟩
  have z := (being_exposed a n i h b).1.not.mp t
  have r : i = 1 := by
    unfold endLive at h; unfold atFront at z
    norm_num [p₂,p₀,delta,healSpan] at z; omega
  have f : Fourteen.higher u := by
    refine ⟨false,fun q => (end_index a n i h b false).1 q.2,?_⟩
    simp [u,endView,atBody,endRow,r,sign]
    decide
  dsimp only
  rw [fast_decay _ _ t f]
  exact ⟨rfl,rfl⟩

end
end Gacs.Paper.Fifteen
