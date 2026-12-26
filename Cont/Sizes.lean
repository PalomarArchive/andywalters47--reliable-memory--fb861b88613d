module

public import Cont.Bandsoon
public import Cont.Lowarmb

/-! **The sizes of the parts of a window**, in colony widths of upper dwells. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}

/-- The time from a row within `bandB` of its turn to the turn. -/
def bandW {p : Design} {d : ℝ} (j : Stage p d) : ℕ := 132*(bandB j*highN j.s)

theorem open_least (j : Stage (Assembly.receiver.design g) g.val) : ripeN j ≤ openN j+200000*(j.s.Q*highN j.s) := by
  have : (132*(j.s.U-j.s.Q)+1550*j.s.Q+1300)*highN j.s ≤ (132*(j.s.U-1402*j.s.Q)+1550*j.s.Q+1300)*highN j.s+200000*(j.s.Q*highN j.s) := by
    rw [← mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold openN roundN rollN ripeN
  omega

/-- All sizes: X is one colony width of upper dwells, P the period of a row, T and L the upper and lower dwell of the level above. -/
theorem bulk (F : funded j.s) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q) :
    ripeN j+9000000000000000*(j.s.Q*highN j.s) ≤ highN j.s.next ∧ 1000000000000000000*(j.s.Q*highN j.s) ≤ ripeN j ∧
      402*highN j.s.next ≤ 403*lowN j.s.next ∧ lowN j.s.next ≤ highN j.s.next ∧ 300*bandW j ≤ ripeN j ∧
      openN j ≤ shortN j+ripeN j := by
  have H := highN_pos j
  have two := (stages j.s).1
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have pl := period_long F K
  have big := (period_size F K).1
  have RQ := Nat.mul_le_mul_right j.s.Q R
  have ra := ratio j.s.next
  have hn := high_next j
  have b1 : 400*bandB j ≤ j.s.U := Nat.mul_div_le _ _
  have e0 : ripeN j = 2819*highN j.s+(132*(j.s.U-j.s.Q)+1550*j.s.Q+1300)*highN j.s := rfl
  have u1 := Nat.mul_le_mul_right (highN j.s) (show 132*(j.s.U-j.s.Q)+1550*j.s.Q+1300+9100000000000000*j.s.Q ≤ 132*j.s.U+j.s.plan.R*j.s.Q by omega)
  have u2 := Nat.mul_le_mul_right (highN j.s) (show 1000000000000000000*j.s.Q ≤ 132*(j.s.U-j.s.Q)+1550*j.s.Q+1300 by omega)
  have u3 := Nat.mul_le_mul_right (highN j.s) (show 300*(132*bandB j) ≤ 132*(j.s.U-j.s.Q)+1550*j.s.Q+1300 by omega)
  have e1 : (132*(j.s.U-j.s.Q)+1550*j.s.Q+1300+9100000000000000*j.s.Q)*highN j.s =
      (132*(j.s.U-j.s.Q)+1550*j.s.Q+1300)*highN j.s+9100000000000000*(j.s.Q*highN j.s) := by ring
  have e2 : (132*j.s.U+j.s.plan.R*j.s.Q)*highN j.s = highN j.s.next := by rw [hn]; ring
  have e3 : 300*(132*bandB j)*highN j.s = 300*bandW j := by unfold bandW; ring
  have e4 : 1000000000000000000*j.s.Q*highN j.s = 1000000000000000000*(j.s.Q*highN j.s) := by ring
  rw [e1,e2] at u1
  rw [e4] at u2
  rw [e3] at u3
  have lh : lowN j.s.next ≤ highN j.s.next := by
    have := (limits j.s.next).2.2.2.1
    rw [← low_cast,← high_cast] at this
    exact_mod_cast this
  exact ⟨by omega,by omega,ra,lh,by omega,(outset_time (j := j) wide big).2.2⟩

end
end Gacs.Paper.SteadyBirth
