module

public import Gacs.Paper.Frontier.ReceiptHoldPin

/-! §16.4 → §18.4. Bound the lifetime of a single reservation even
when its date is later than the first reading. Use the same paid
sweep as MarchRise and charge four Q age increments to that sweep. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

theorem BodyStrip.leaseRise (body : j.BodyStrip o a b i)
    (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w)
    (young : (stateRow j.r j.h o w n).age.val ≤ Gap15.stopAt j.s)
    (room : w+2450*(j.s.Q:Time)*j.s.high ≤ t) (last : t ≤ b) :
    (stateRow j.r j.h o w n).age.val + 4*j.s.Q < (stateRow j.r j.h o t n).age.val := by
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have Q : (0:Time) < j.s.Q := Nat.cast_pos.mpr (by have := (stages j.s).1; omega)
  have lt {r s : Time} (h : r < s) :
      w + r*j.s.Q*j.s.high < w + s*j.s.Q*j.s.high :=
    add_lt_add_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h Q) H) _
  let u := w+2440*(j.s.Q:Time)*j.s.high
  have ut : u < t := (lt (by norm_num : (2440:Time)<2450)).trans_le room
  have wu : w ≤ u := le_self_add
  have au : a ≤ u := le_self_add.trans (late.trans wu)
  have ub := ut.trans_le last
  have atU : depthTime j.s w (2*j.s.Q)+2*j.s.high ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (show (2:Time) ≤ 2820 by norm_num) zero_le) _).trans
      ((deepPrice j.s w).trans (lt (by norm_num : (1360:Time)<2440)).le)
  have row := body.rows u ⟨au,ub.le⟩
  have before : j.beforeCut o (Nineteen.place j.s o n) u :=
    ⟨j.row_resident row on,lt_trans (Nat.lt_succ_self _)
      (whole_early row body.inside on (body.low _ ⟨au,ub⟩)),.inr (row.2.2 _ on).2⟩
  have band := body.stable late (atU.trans ub.le)
  have price := band.paid (body.prefixPrice on late young)
    (le_self_add.trans atU) ub.le before
  apply lt_of_lt_of_le _ (body.monotone on (late.trans wu) ut.le last)
  by_contra! bad
  let d := (j.s.U-(stateRow j.r j.h o w n).age.val)*132
  let q : Event := ⟨Nineteen.place j.s o n,u⟩
  have less : d ≤ reserve j.s (age j.r j.h q 0) (radius j.r j.h q) 0 + 528*j.s.Q := by
    change (headAt j.r j.h q).age.val ≤ _ at bad
    simp only [age,zero_mul,add_zero,reserve,d]
    omega
  have contradiction : u ≤ w+2428*(j.s.Q:Time)*j.s.high := by
    apply le_of_add_le_add_right (a := (d:Time)*j.s.high)
    calc
      _ ≤ u + ((reserve j.s (age j.r j.h q 0) (radius j.r j.h q) 0 + 528*j.s.Q:ℕ):Time)*j.s.high :=
        add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr less) zero_le) _
      _ = (u + (reserve j.s (age j.r j.h q 0) (radius j.r j.h q) 0:Time)*j.s.high) +
          528*(j.s.Q:Time)*j.s.high := by push_cast; ring
      _ ≤ (w+1900*(j.s.Q:Time)*j.s.high+(d:Time)*j.s.high) +
          528*(j.s.Q:Time)*j.s.high := add_le_add_left price _
      _ = _ := by ring
  exact (lt (by norm_num : (2428:Time)<2440)).not_ge contradiction

end
end Gacs.Paper.Frontier.Stage

