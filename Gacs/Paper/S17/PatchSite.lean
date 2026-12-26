module

public import Gacs.Paper.S17.PatchCost

/-! §16.4. Reserve two test columns well inside the body, separated by more than the full influence width. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- The scheduled size dominates the column separation and the full
duration of the local recovery. No increase in the scale is needed. -/
theorem patch_size {s : Level} (room : 400000000 ≤ s.plan.R) :
    100000000000 ≤ s.Q := by
  change 100000000000 ≤ s.plan.R ^ (s.n+2)
  exact le_trans (show 100000000000 ≤ (400000000:ℕ)^2 by decide)
    ((Nat.pow_le_pow_left room 2).trans
      (Nat.pow_le_pow_right (by omega : 0 < s.plan.R) (by omega)))

/-- The ordinary protected column remains below the activation margin
on any fresh capture, and enters the late band on a full high row. -/
structure Core (s : Level) (i : ℕ) : Prop where
  size : 100000000000 ≤ s.Q
  left : i ≤ s.Q/2 + 2000000000
  right : s.Q/2 ≤ i + 2000000000

theorem Core.space {s : Level} (c : Core s i) : inside s i 1000000000 := by
  rcases c with ⟨sz,l,r⟩
  unfold inside
  omega

theorem Core.inner {s : Level} (c : Core s i) : 0 < i ∧ i+1 < s.Q := by
  have p := c.space
  unfold inside at p
  omega

theorem Core.young (c : Core j.s i) (m : members j.r j.h x t) (lo : lowRow j.r j.h x t) :
    (stateRow j.r j.h x t i).age.val + 4223 ≤ j.s.Q := by
  change 4*(stateRow j.r j.h x t (j.s.Q/2)).age.val ≤ 3*j.s.Q at lo
  have sz := c.size
  have n := pitch_distance m.2.1 (by omega : j.s.Q/2 < j.s.Q) i
    (Nat.lt_of_succ_lt c.inner.2) c.right c.left
  omega

theorem Core.early (c : Core j.s i) (m : members j.r j.h x t) (lo : lowRow j.r j.h x t) :
    j.belowAt x i t := by
  have n := c.young m lo
  unfold belowAt Level.U
  omega

theorem Core.late (c : Core j.s i) (m : members j.r j.h x t) (hi : highRow j.r j.h x t) :
    ¬ j.belowAt x i t := by
  change 4*j.s.U ≤ 4*(stateRow j.r j.h x t (j.s.Q/2)).age.val + 3*j.s.Q at hi
  have sz := c.size
  have n := pitch_distance m.2.1 (Nat.lt_of_succ_lt c.inner.2) _
    (by omega : j.s.Q/2 < j.s.Q) c.left c.right
  unfold belowAt
  omega

end Stage

end
end Gacs.Paper.Frontier
