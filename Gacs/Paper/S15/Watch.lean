module

public import Gacs.Paper.S15.Layer

/-! Run the actual depth recurrence along
the fragment in §15.1. A shrinking interval
cannot make the stored depth exceed its initial
available length when initialized at one. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (a : Age s) (n : ℕ) (z : ℤ)

def stripDepth : ℕ → ℤ → Bool → Depth
  | 0,_,_ => count 1
  | m+1,x,j => watch (paired (atStrip a m x) j ∧ ¬endCell j (strip a m x).toHead)
      (stripDepth m (x+sign j) j)

/-- A surviving cell can see at most the
distance to the original end on that side,
counting itself. This does not assume the
Depth field is always the true depth. -/
theorem depth_left (j : Bool) (g : survives n z) :
    ((stripDepth a n z j).val:ℤ) ≤ 8-sign j*z := by
  induction n generalizing z with
  | zero =>
    have l := (inside_strip _ _).mp g
    cases j <;> norm_num [stripDepth,count,healSpan,delta,sign] <;> omega
  | succ m ih =>
    have e : survives m z := Nat.lt_of_succ_lt g
    have k := (inside_strip _ _).mp g
    rw [stripDepth,watch]
    split
    · rename_i b
      have l := ih _ ((strip_pair a _ _ _ e).mp b.1)
      unfold count
      cases j <;> simp [sign] at l ⊢ <;> omega
    · cases j <;> norm_num [count,healSpan,delta,sign] <;> omega

/-- Thus every exposed end satisfies
the depth guard of Algorithm 14.3. -/
theorem strip_shallow (j : Bool) (g : survives n z) :
    (stripDepth a n z j).val ≤ delta := by
  have l := (inside_strip _ _).mp g
  have q := depth_left a n z j g
  cases j <;> simp [delta,sign] at q ⊢ <;> omega

/-- During exactly the last 264 steps
of each survivor the two guards of Purge
call for death on at least one side. -/
theorem strip_purge (g : survives n z) :
    purge (atStrip a n z) (stripDepth a n z) ↔ expires z ≤ n+264 := by
  have e : ∀ j, purgeGuard (atStrip a n z) (stripDepth a n z) j ↔
      ¬ survives n (z+sign j) := by
    intro j
    rw [purgeGuard,strip_edge _ _ _ _ g,iff_iff_eq]
    simp [strip_shallow a _ _ _ g]
  rw [purge_choice,e,e]
  simp only [survives,expires,sign,Bool.false_eq_true,ite_false,ite_true]
  unfold survives expires at g
  omega

end
end Gacs.Paper.Fifteen
