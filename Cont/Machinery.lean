module

public import Cont.Fieldform
public import Cont.Rulelaw
public import Cont.Orderly
public import Gacs.Paper.Time19.ClockCopy

/-! **The machine of the library has the record `Machine`**, so `contested_birth` holds for it without a condition. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open scoped Classical ENNReal
noncomputable section

theorem late_safe {p : Design} {d : ℝ} (j : Stage p d) : lateSafe j :=
  fun _ _ g old _ _ due => due.1.2.2.2.2.2 (.inr ⟨g,old⟩)

variable {g : Goal} (j : Stage (Assembly.receiver.design g) g.val)

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem room_large : 10000000000000000 ≤ j.s.plan.R :=
  (by decide : 10000000000000000 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)

theorem limit_large : 2^46 ≤ j.s.plan.K := (Ribbon.receiver305 g).cost.ge

theorem open_loose : openLoose j := by
  intro z c h
  have R := Nat.mul_le_mul_right j.s.Q (room_large j)
  have K := Nat.mul_le_mul_right j.s.Q (limit_large j)
  unfold turnN at h
  change 264*(stateRow j.r j.h z c (j.s.Q/2)).age.val ≤ j.s.plan.R*j.s.Q ∧
    2*(stateRow j.r j.h z c (j.s.Q/2)).age.val ≤ j.s.plan.K*j.s.Q+2*j.s.Q
  constructor <;> omega

theorem machine : Machine j where
  fund := Gap15.affordable ((by decide : 400000000 ≤ 10000000000000000).trans (room_large j))
  R4 := ordered_all j
  R5 := late_safe j
  LO := open_loose j
  K := (by decide : 4096 ≤ 2^46).trans (limit_large j)
  R := room_large j
  room := Assembly.receiver.room g
  wide := by
    have big : 400000000 ≤ j.s.plan.R := (by decide : 400000000 ≤ 10000000000000000).trans (room_large j)
    exact (Nat.pow_le_pow_left big 2).trans (Nat.pow_le_pow_right (show 1 ≤ j.s.plan.R by omega) (show 2 ≤ j.s.n+2 by omega))
  law := ⟨stageLaw j,rfl⟩

end
end Gacs.Paper.SteadyBirth
