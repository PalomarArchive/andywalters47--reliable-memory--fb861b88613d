module

public import Gacs.Paper.Time19.Beat

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi t v w q : Time} {pivot : ℕ}

namespace Beat
variable (h : Beat j o w q v)
include h

theorem previousAge :
    (seenAt j o q).center.age.val = level j o w := by
  change level j o q = level j o w
  unfold level Ballot.ageAt
  rw [h.old]

theorem rose (change : level j o w < level j o v) :
    left j o w = 1 ∧ mayMarch (seenAt j o q) := by
  apply (Thirteen.moves (seenAt j o q) (j.data o w).marchWait).mp
  intro same
  have n : (march (seenAt j o q) (j.data o w).marchWait).1.age.val = level j o v := h.age
  rw [same,h.previousAge] at n
  exact change.ne n

theorem short (small : left j o v < Seventeen.pause) :
    level j o w = level j o v ∧ left j o w = left j o v + 1 ∧ mayMarch (seenAt j o q) := by
  let a := seenAt j o q
  let b := (j.data o w).marchWait
  have out : (resumed a b).val = left j o v := congrArg Fin.val h.count
  have allow : mayMarch a := by
    by_contra no
    exact small.not_ge (out ▸ (show Seventeen.pause ≤ (resumed a b).val from (bypass a b no).2))
  have ready : (march a b).1 = a.center := by
    by_contra advanced
    rw [spaced _ _ advanced] at out
    change 132 = left j o v at out
    rw [←out] at small
    exact (by decide : ¬132 < Seventeen.pause) small
  have same : (march a b).1.age.val = level j o v := h.age
  rw [ready] at same
  refine ⟨h.previousAge.symm.trans same,?_,allow⟩
  rw [resumed,ite_eq_right (fun k => k.2.2 allow)] at out
  change b.val = left j o v + 1
  change left j o v < 65 at small
  simp only [march,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq] at out
  split_ifs at out <;> simp only [loaded] at out <;> unfold p₁ p₀ at out <;> omega

end Beat

end
end Gacs.Paper.Frontier.Time19
