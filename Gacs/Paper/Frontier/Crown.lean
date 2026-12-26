module

public import Gacs.Paper.Frontier.CrownRow

/-! §20.2. Deduct the terminal comparison from the spare
part of the RQ allowance. No change to the receiver clock. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

private theorem spare (s : Level) {a d k : ℕ}
    (ag : a ≤ s.U+2*s.Q) (near : d ≤ 2*s.Q)
    (fee : k ≤ s.plan.R*s.Q/2 + linkPrice*(2*s.Q)) :
    p₁*a + linkPrice*d + k + 2*s.Q + 6 < hiFactor s.plan.R s.n := by
  have b := (period_factors s.plan.large s.n).2
  rw [Twelve.elapsed] at b
  change _ = _ + s.plan.R*s.Q at b
  have room : 7290 ≤ s.plan.R := by
    refine le_trans ?_ s.plan.ample
    exact le_trans (by decide : 7290 ≤ 9^3*(9+1))
      (Nat.mul_le_mul (Nat.pow_le_pow_left s.plan.wide _) (Nat.add_le_add_right s.plan.wide _))
  have g := Nat.mul_le_mul_right s.Q room
  have q := (stages s).1
  norm_num [linkPrice,p₁,p₀] at b fee ⊢
  omega

theorem crown_bound (path : Delay j.r j.h e.u (e.point e.crown) e.crown.turns e.crown.cap) :
    e.v + 6*j.s.high < e.u + j.s.next.high := by
  obtain ⟨k,c,route⟩ := path.route
  have limit : age j.r j.h (e.point e.crown) e.crown.turns ≤ j.s.U + 2*j.s.Q := by
    unfold age
    rcases e.crown_turn with h | ⟨h,w⟩
    · rw [h,zero_mul]
      have : (headAt j.r j.h (e.point e.crown)).age.val < j.s.U := (headAt j.r j.h (e.point e.crown)).age.isLt
      omega
    rw [h,one_mul,add_comm]
    exact Nat.add_le_add_left w _
  have unit : (Nineteen.lookback j.s:Time) = (2*j.s.Q:Time)*j.s.high := by
    unfold Nineteen.lookback Level.high;push_cast;rfl
  have last : e.v ≤ (e.point e.crown).t + (2*j.s.Q:Time)*j.s.high :=
    e.stamp_is_last.2.1.le.trans_eq (congrArg (e.stamp+·) unit)
  rw [e.crown_cap] at c
  have m := spare j.s limit (e.rowBound e.crown) c
  have f := timeline j.r j.h route
  refine lt_of_le_of_lt (add_le_add_left (last.trans (add_le_add_left f _)) _) ?_
  rw [add_assoc e.u,add_assoc,← add_mul,← add_mul]
  change _ < e.u+↑(upper j.s.plan.R (j.s.n+1))
  rw [upper,mul_comm (upper j.s.plan.R j.s.n),Nat.cast_mul]
  apply add_lt_add_right
  have z := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  unfold Twenty.slope
  exact mul_lt_mul_of_pos_right (by exact_mod_cast m) z

/-- The fixed endpoint works for every previously permitted
physical trace and still implies the required upper bound. -/
theorem crown_ready : e.CrownGoal :=
  ⟨e.crown,e.crown_turn,e.crown_cap,e.crown_extend,e.crown_bound⟩

end Stage.Pending
end
end Gacs.Paper.Frontier
