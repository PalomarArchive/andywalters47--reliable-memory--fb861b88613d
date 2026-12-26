module

public import Gacs.Paper.Frontier.ReceiptCoilLatePrice

/-! §16.4. A member kept at the initial age for the full selected 3000Q interval would run past its timer debt. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

namespace SpanRear
variable {l h : Time} (r : SpanRear j o a b i n w k l h)
include r

theorem raises (room : l+3000*(j.s.Q:Time)*j.s.high ≤ h) :
    (stateRow j.r j.h o w n).age.val < (stateRow j.r j.h o h n).age.val := by
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have Q : (0:Time) < j.s.Q := Nat.cast_pos.mpr (by have := (stages j.s).1; omega)
  have lt {r s : Time} (h : r < s) :
      l + r*j.s.Q*j.s.high < l + s*j.s.Q*j.s.high :=
    add_lt_add_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h Q) H) _
  let u := l+2500*(j.s.Q:Time)*j.s.high
  have ut : u < h := (lt (by norm_num : (2500:Time)<3000)).trans_le room
  have lu : l ≤ u := le_self_add
  have wu : w ≤ u := le_self_add.trans (r.lag.trans lu)
  have au : a ≤ u := le_self_add.trans (r.late.trans wu)
  have ub := ut.trans_le r.last
  have atU : depthTime j.s l (2*j.s.Q)+2*j.s.high ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (show (2:Time) ≤ 2820 by norm_num) zero_le) _).trans
      ((deepPrice j.s l).trans (lt (by norm_num : (1360:Time)<2500)).le)
  have row := r.body.rows u ⟨au,ub.le⟩
  have before : j.beforeCut o (Nineteen.place j.s o n) u :=
    ⟨j.row_resident row r.pitch,lt_trans (Nat.lt_succ_self _)
      (whole_early row r.body.inside r.pitch (r.body.low _ ⟨au,ub⟩)),.inr (row.2.2 _ r.pitch).2⟩
  have band := r.stable (atU.trans ut.le)
  have price := band.paidKept r.marches (kept_body r.pitch) r.prefixKept
    (le_self_add.trans atU) ut.le before
  apply lt_of_lt_of_le _ (r.body.monotone r.pitch (r.late.trans wu) ut.le r.last)
  by_contra! bad
  let d := (j.s.U-(stateRow j.r j.h o w n).age.val)*132
  let q : Event := ⟨Nineteen.place j.s o n,u⟩
  have less : d ≤ reserve j.s (age j.r j.h q 0) (radius j.r j.h q) 0 := by
    change (headAt j.r j.h q).age.val ≤ _ at bad
    simp only [age,zero_mul,add_zero,reserve,d]
    omega
  have contradiction : u ≤ l+2360*(j.s.Q:Time)*j.s.high :=
    le_of_add_le_add_right ((add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=Time) |>.mpr less) zero_le) u).trans price)
  exact (lt (by norm_num : (2360:Time)<2500)).not_ge contradiction

end SpanRear

end
end Gacs.Paper.Frontier.Stage
