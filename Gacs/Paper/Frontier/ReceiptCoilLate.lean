module

public import Gacs.Paper.Frontier.ReceiptCoilLateInterval

/-! VERIFIER #4309. Relative service through contraction for §§18 and 19.4. Same-age exemptions at the nearest growth sites can require dropping two timing intervals. March and Purge are unchanged. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

theorem BodyStrip.lateRise (body : j.BodyStrip o a b i)
    (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w)
    (room : w+12000*(j.s.Q:Time)*j.s.high ≤ t) (last : t ≤ b) :
    (stateRow j.r j.h o w n).age.val < (stateRow j.r j.h o t n).age.val := by
  by_cases young : (stateRow j.r j.h o w n).age.val ≤ Gap15.stopAt j.s
  · exact body.relativeRise on late young ((add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num : (2000:Time) ≤ 12000) zero_le) zero_le) _).trans room) last
  let k := (stateRow j.r j.h o w n).age.val-4*j.s.Q
  have q := (stages j.s).1
  have enough : 4*j.s.Q ≤ Gap15.stopAt j.s := by
    rw [body.fund.fit.2.1]
    exact (Nat.mul_le_mul_right _ (by decide : 4 ≤ Gap15.expandAges)).trans le_add_self
  have rear : j.Rear o a b i n w k := by
    have bound : (stateRow j.r j.h o w n).age.val < j.s.U :=
      (stateRow j.r j.h o w n).age.isLt
    refine ⟨body,on,late,?_,?_⟩ <;> unfold k <;> omega
  let D := 3000*(j.s.Q:Time)*j.s.high
  have large : j.s.high ≤ D := by
    have min : (1:Time) ≤ 3000*(j.s.Q:Time) := by
      exact_mod_cast (show 1 ≤ 3000*j.s.Q by omega)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right min (zero_le : (0:Time) ≤ j.s.high)
  have finish : w+D+D+D+D ≤ t := by
    refine le_trans ?_ room
    exact le_of_eq (by unfold D;ring)
  have advance : ∀ x : Time, w ≤ x → x ≤ t →
      (stateRow j.r j.h o w n).age.val < (stateRow j.r j.h o x n).age.val →
      (stateRow j.r j.h o w n).age.val < (stateRow j.r j.h o t n).age.val :=
    fun x wx xt old => old.trans_le (body.monotone on (late.trans wx) xt last)
  rcases rear.choose (add_le_add_right large w) le_self_add le_self_add le_self_add
      (finish.trans last) with h|h|h
  · exact advance _ (le_self_add.trans le_self_add) (le_self_add.trans
      (le_self_add.trans finish)) (h.raises le_rfl)
  · exact advance _ (le_self_add.trans (le_self_add.trans le_self_add))
      (le_self_add.trans finish) (h.raises le_rfl)
  exact advance _ (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
      finish (h.raises le_rfl)

theorem risesLate : LateRiseTarget := by
  intro p e j o a b w t i n body
  exact body.lateRise

#print axioms risesLate

end
end Gacs.Paper.Frontier.Stage
