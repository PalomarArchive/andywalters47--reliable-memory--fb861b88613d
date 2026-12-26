module

public import Gacs.Paper.Frontier.MarchEnd

/-! §16.4 → §18.1. Every addressed member has a strictly
newer clock after 2000 Q upper dwells in a full warm strip,
provided its initial reading is before the shrink reserve.
The interval need not begin on a switch or a common phase. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

theorem BodyStrip.relativeRise (body : j.BodyStrip o a b i)
    (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w)
    (young : (stateRow j.r j.h o w n).age.val ≤ Gap15.stopAt j.s)
    (room : w+2000*(j.s.Q:Time)*j.s.high ≤ t) (last : t ≤ b) :
    (stateRow j.r j.h o w n).age.val < (stateRow j.r j.h o t n).age.val := by
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have Q : (0:Time) < j.s.Q := Nat.cast_pos.mpr (by have := (stages j.s).1; omega)
  have lt {r s : Time} (h : r < s) :
      w + r*j.s.Q*j.s.high < w + s*j.s.Q*j.s.high :=
    add_lt_add_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h Q) H) _
  let u := w+1950*(j.s.Q:Time)*j.s.high
  have ut : u < t := (lt (by norm_num : (1950:Time)<2000)).trans_le room
  have wu : w ≤ u := le_self_add
  have au : a ≤ u := le_self_add.trans (late.trans wu)
  have ub := ut.trans_le last
  have atU : depthTime j.s w (2*j.s.Q)+2*j.s.high ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (show (2:Time) ≤ 2820 by norm_num) zero_le) _).trans
      ((deepPrice j.s w).trans (lt (by norm_num : (1360:Time)<1950)).le)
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
  have less : d ≤ reserve j.s (age j.r j.h q 0) (radius j.r j.h q) 0 := by
    change (headAt j.r j.h q).age.val ≤ _ at bad
    simp only [age,zero_mul,add_zero,reserve,d]
    omega
  have contradiction : u ≤ w+1900*(j.s.Q:Time)*j.s.high :=
    le_of_add_le_add_right ((add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=Time) |>.mpr less) zero_le) u).trans price)
  exact (lt (by norm_num : (1900:Time)<1950)).not_ge contradiction

end
end Gacs.Paper.Frontier.Stage
