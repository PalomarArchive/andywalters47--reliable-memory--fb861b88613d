module

public import Gacs.Paper.Frontier.ReceiptCoilAcrossPin

/-! §16.4 → §19.4. A warm clock within the final fourteen colony widths cannot spend a full additional five thousand widths on a retained rear. -/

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

theorem marginToCut (close : j.s.U ≤ (stateRow j.r j.h o w n).age.val + 14*j.s.Q) :
    h < l+5000*(j.s.Q:Time)*j.s.high := by
  by_contra! room
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have Q : (0:Time) < j.s.Q := Nat.cast_pos.mpr (by have := (stages j.s).1; omega)
  have lt {r s : Time} (h : r < s) :
      l + r*j.s.Q*j.s.high < l + s*j.s.Q*j.s.high :=
    add_lt_add_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h Q) H) _
  let u := l+4500*(j.s.Q:Time)*j.s.high
  have ut : u < h := (lt (by norm_num : (4500:Time)<5000)).trans_le room
  have lu : l ≤ u := le_self_add
  have wu : w ≤ u := le_self_add.trans (r.lag.trans lu)
  have au : a ≤ u := le_self_add.trans (r.late.trans wu)
  have ub := ut.trans_le r.last
  have atU : depthTime j.s l (2*j.s.Q)+2*j.s.high ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (show (2:Time) ≤ 2820 by norm_num) zero_le) _).trans
      ((deepPrice j.s l).trans (lt (by norm_num : (1360:Time)<4500)).le)
  have row := r.body.rows u ⟨au,ub.le⟩
  have before : j.beforeCut o (Nineteen.place j.s o n) u :=
    ⟨j.row_resident row r.pitch,lt_trans (Nat.lt_succ_self _)
      (whole_early row r.body.inside r.pitch (r.body.low _ ⟨au,ub⟩)),.inr (row.2.2 _ r.pitch).2⟩
  have band := r.stable (atU.trans ut.le)
  have price := band.paidKept r.marches (kept_body r.pitch) r.prefixKept
    (le_self_add.trans atU) ut.le before
  let d := (j.s.U-(stateRow j.r j.h o w n).age.val)*132
  have charge : d ≤ 1848*j.s.Q := by unfold d; omega
  have bound : (d:Time) ≤ 1848*(j.s.Q:Time) := by exact_mod_cast charge
  have contradiction : u ≤ l + 4208*(j.s.Q:Time)*j.s.high := calc
    _ ≤ _ := le_self_add.trans price
    _ ≤ l+2360*(j.s.Q:Time)*j.s.high+1848*(j.s.Q:Time)*j.s.high :=
      add_le_add_right (mul_le_mul_of_nonneg_right bound zero_le) _
    _ = _ := by ring
  exact (lt (by norm_num : (4208:Time)<4500)).not_ge contradiction
end SpanRear

theorem BodyStrip.endCost (body : j.BodyStrip o a b i)
    (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w)
    (close : j.s.U ≤ (stateRow j.r j.h o w n).age.val + 14*j.s.Q) :
    b ≤ w+20000*(j.s.Q:Time)*j.s.high := by
  by_contra! exceeds
  let k := (stateRow j.r j.h o w n).age.val-4*j.s.Q
  have q := (stages j.s).1
  have enough : 20*j.s.Q ≤ j.s.U := by
    rw [body.fund.fit.2.2]
    exact (Nat.mul_le_mul_right _ (by decide : 20 ≤ Gap15.shrinkAges)).trans le_add_self
  have rear : j.Rear o a b i n w k := by
    have bound : (stateRow j.r j.h o w n).age.val < j.s.U :=
      (stateRow j.r j.h o w n).age.isLt
    refine ⟨body,on,late,?_,?_⟩ <;> unfold k <;> omega
  let D := 5000*(j.s.Q:Time)*j.s.high
  have large : j.s.high ≤ D := by
    have min : (1:Time) ≤ 5000*(j.s.Q:Time) := by
      exact_mod_cast (show 1 ≤ 5000*j.s.Q by omega)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right min (zero_le : (0:Time) ≤ j.s.high)
  have finish : w+D+D+D+D ≤ b := by
    refine le_trans ?_ exceeds.le
    exact le_of_eq (by unfold D;ring)
  rcases rear.choose (add_le_add_right large w) le_self_add le_self_add le_self_add
      finish with r|r|r <;> exact (r.marginToCut close).not_ge le_rfl


end
end Gacs.Paper.Frontier.Stage
