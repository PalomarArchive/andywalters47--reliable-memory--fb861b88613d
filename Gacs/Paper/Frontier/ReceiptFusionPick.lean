module

public import Gacs.Paper.Frontier.ReceiptFusionRoom

/-! Pick the tower once, before any path. Strengthening the free
size cutoff on the original available theorem preserves the installed
text, 128 boxes, K, costs and every other physical constraint. -/

@[expose] public section

namespace Gacs.Paper.Frontier.ReceiptFusion
open RS RS.Wire Eleven Twelve Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2600000
variable {s : Level} {r l : ℕ}

/-- For an abstract exponent, so that no kernel computes the power. -/
theorem exponent_le {C r : ℕ} (exp : 210*(3^C)^5 ≤ 210*(3^r)^5) : C ≤ r := by
  by_contra! t
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 3) t
  exact exp.not_gt (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left lt (by decide)) (by decide))

theorem roomPossible : RoomGoal := by
  intro p g K pos v
  obtain ⟨C,price⟩ := exists_eq (a' := scalarPrice Access.fixed 129)
  obtain ⟨cutoff,size⟩ := exists_eq (a' := max (Assembly.threshold v) (210*(3^C)^5))
  obtain ⟨plan,r,ok,margins,k,h,high,rest⟩ :=
    Height.available v g.val g.property K pos cutoff
  rw [size] at high
  have fee := (max_le_iff.mp high).1
  have exp := (max_le_iff.mp high).2
  rw [ok.rate,ok.base] at exp
  have bound : C ≤ r := exponent_le exp
  refine ⟨⟨plan,r,ok,fun n => (rest n).1,margins,k,h,fee,fun n => (rest n).2⟩,?_⟩
  intro n
  exact singleRoom ok margins.ready.1 (s:=⟨plan,n⟩) (by change scalarPrice _ plan.h ≤ _; rw [h,← price]; exact bound)

end
end Gacs.Paper.Frontier.ReceiptFusion
