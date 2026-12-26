module

public import Gacs.Paper.S15.Five

/-! Follow Algorithm 13.3 on the five
damaged letters. The timer inputs are arbitrary.
This is a projection, not a full history. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level) (u : StageDate s) (θ : ℕ → ℤ → Counter p₁)

def marchFive : ℕ → ℤ → Cell s
  | 0,z => fiveCells s u z
  | n+1,z => (march (atBody (marchFive n) z) (θ n z)).1

/-- The five center-relative addresses
remain fixed. Age is at least the initial
age and grows at most one each tick. -/
theorem young_marks (z : ℤ) (p : five z) (n : ℕ) :
    let x := marchFive s u θ n z
    x.kind = .germ ∧ x.addr.val = center s+z ∧
      x.size = fiveSize s ∧ x.stageStart = fiveStart s u ∧ x.stageEnd = fiveEnd s u ∧
      u.start.val+1 ≤ x.age.val ∧ x.age.val ≤ u.start.val+1+n := by
  induction n with
  | zero =>
    have q := five_data s u z p
    exact ⟨q.1,q.2.1,rfl,rfl,rfl,le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨k,d,r,w,e,l,up⟩ := ih

    have alt : marchFive s u θ (n+1) z = marchFive s u θ n z ∨
        (marchFive s u θ (n+1) z = plus (marchFive s u θ n z) ∧
        (marchFive s u θ n z).age.val < s.U-1) := by
      change (march (atBody (marchFive s u θ n) z) (θ n z)).1 = _ ∨
        (march (atBody (marchFive s u θ n) z) (θ n z)).1 = _ ∧ _
      unfold march
      split
      · rename_i h
        exact Or.inr ⟨rfl,h.2.2.1⟩
      exact Or.inl rfl
    dsimp only
    rcases alt with f|⟨f,a⟩
    · rw [f]
      exact ⟨k,d,r,w,e,l,by omega⟩
    rw [f,(plus_age a).1]
    exact ⟨k,d,r,w,e,by omega,by omega⟩

/-- The four interior sibling links remain
intact on all these projected rows for any
timer phases. -/
theorem young_link (z : ℤ) (j : Bool) (p : five z) (q : five (z+sign j)) (n : ℕ) :
    siblings (marchFive s u θ n z) (marchFive s u θ n (z+sign j)) j := by
  induction n with
  | zero => exact five_pair s u z j p q
  | succ n ih =>
    have e : (atBody (marchFive s u θ n) (z+sign j)).side (!j) = marchFive s u θ n z := by
      simp [atBody,reverse_sign]
    exact (march_pair (atBody (marchFive s u θ n) z) (atBody (marchFive s u θ n) (z+sign j))
      (θ n z) (θ n (z+sign j)) j rfl rfl rfl e ih
      (fun h => Kind.noConfusion ((young_marks s u θ z p n).1.symm.trans h.1))
      (fun h => Kind.noConfusion ((young_marks s u θ (z+sign j) q n).1.symm.trans h.1))).1

end
end Gacs.Paper.Fifteen
