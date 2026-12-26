module

public import Gacs.Paper.S19.Capture

/-! A bound only for physical execution. A capture demands the
stricter lowRow. A resumed work period only needs a small start. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open Eleven Twelve Thirteen SelfOrg
variable {s : Level} {L U : Layer}
    {r : Reader s L U} {h : History ℤ L.S} {o : ℤ} {a : Time}

def openingAge (r : Reader s L U) (h : History ℤ L.S) (o : ℤ) (a : Time) :=
  264*(stateRow r h o a (s.Q/2)).age.val ≤ s.plan.R*s.Q ∧
    2*(stateRow r h o a (s.Q/2)).age.val ≤ s.plan.K*s.Q+2*s.Q

theorem lowRow.opening (p : lowRow r h o a) : openingAge r h o a := by
  unfold lowRow at p
  unfold openingAge
  have wide := s.plan.wide
  have room : 198 ≤ s.plan.R := le_trans (le_trans (by decide : 198 ≤ 9^3*(9+1))
    (Nat.mul_le_mul (Nat.pow_le_pow_left wide _) (Nat.add_le_add_right wide _))) s.plan.ample
  have := Nat.mul_le_mul_right s.Q room
  constructor <;> omega

/-- The former bound, age ≤ Q, is a start. -/
theorem opening_of_small (p : (stateRow r h o a (s.Q/2)).age.val ≤ s.Q) : openingAge r h o a := by
  unfold openingAge
  have wide := s.plan.wide
  have room : 264 ≤ s.plan.R := le_trans (le_trans (by decide : 264 ≤ 9^3*(9+1))
    (Nat.mul_le_mul (Nat.pow_le_pow_left wide _) (Nat.add_le_add_right wide _))) s.plan.ample
  have := Nat.mul_le_mul_right s.Q room
  constructor <;> omega

end Gacs.Paper.Nineteen
