module

public import Gacs.Paper.Wide.Order

/-! §19.7 → the scalar instruction decoder. Recover all three old operands and the opcode from the word emitted by the scheduler. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Bus
open Twelve
open Strong (Word)
variable {s : Twelve.Level}

open Twenty

theorem low_digit {a r : ℕ} (fit : a < r) (v : ℕ) :
    (a + r*v)%r = a :=
  (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt fit)

theorem high_digit {a r : ℕ} (fit : a < r) (v : ℕ) :
    (a + r*v)/r = v := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_le a |>.trans_lt fit), Nat.div_eq_of_lt fit, Nat.zero_add]

theorem digit_fits {a r v m : ℕ} (fit : a < r) (up : v < m) :
    a + r*v < r*m := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left r up)
  rw [Nat.mul_succ]
  omega

theorem box_fits (i : Box s) : i.val < 2^mailboxBits s :=
  i.isLt.trans_le (Nat.le_pow_clog (by decide) _)

theorem piece_fits (i : Piece s) : i.val < 2^payloadBits s :=
  i.isLt.trans_le (Nat.le_pow_clog (by decide) _)

theorem putSource_fits (z : LaneSource s) : putSource z < 2^moveBits s := by
  rw [moveBits,pow_add]
  apply digit_fits _ (box_fits z.2)
  rcases z with ⟨_|(_|_),i⟩ <;> simp

theorem sourceOf_put (z : LaneSource s) : sourceOf s (putSource z) = some z := by
  rcases z with ⟨_|(_|_),i⟩
  all_goals
    simp only [putSource,Bool.toNat_false,Bool.toNat_true,sourceOf]
    norm_num only [show (0:ℕ) + 4*i.val = 4*i.val by omega]
    simp [Nat.add_mul_div_left,Nat.add_mul_mod_self_left]
    exact i.isLt

theorem putGate_fits (k : LaneOp s) : putGate k < 2^gateBits s := by
  let m := 2^moveBits s
  have pos : 0 < m := by unfold m; positivity
  have sq : m ≤ m*m := Nat.le_mul_of_pos_right m pos
  have cub : m*m ≤ m*(m*m) := Nat.le_mul_of_pos_left _ pos
  have exactWidth : 2^gateBits s = 8*(m*(m*m)) := by
    unfold m gateBits
    rw [pow_add, Nat.mul_comm 3, pow_mul]
    ring
  rw [exactWidth]
  cases k with
  | identity => simp only [putGate]; positivity
  | fill b => simp only [putGate]; cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  | copy a => exact digit_fits (by decide : 3 < 8) ((putSource_fits a).trans_le (sq.trans cub))
  | xor a b =>
    exact digit_fits (by decide : 4 < 8)
      ((digit_fits (putSource_fits a) (putSource_fits b)).trans_le cub)
  | and a b =>
    exact digit_fits (by decide : 5 < 8)
      ((digit_fits (putSource_fits a) (putSource_fits b)).trans_le cub)
  | vote a b c =>
    exact digit_fits (by decide : 6 < 8)
      (digit_fits (putSource_fits a) (digit_fits (putSource_fits b) (putSource_fits c)))

/-- Vote recovers three independent operand indices, including the side of each. -/
theorem opOf_put (k : LaneOp s) : opOf s (putGate k) = k := by
  have lo (z : LaneSource s) := low_digit (putSource_fits z)
  have hi (z : LaneSource s) := high_digit (putSource_fits z)
  have last (z : LaneSource s) := Nat.mod_eq_of_lt (putSource_fits z)
  cases k with
  | identity => rfl
  | fill b => cases b <;> rfl
  | _ =>
    simp only [opOf,putGate,low_digit (by decide : 3 < 8),high_digit (by decide : 3 < 8),
      low_digit (by decide : 4 < 8),high_digit (by decide : 4 < 8),
      low_digit (by decide : 5 < 8),high_digit (by decide : 5 < 8),
      low_digit (by decide : 6 < 8),high_digit (by decide : 6 < 8),
      lo,hi,last,sourceOf_put]

end Gacs.Paper.Uniform.Bus
