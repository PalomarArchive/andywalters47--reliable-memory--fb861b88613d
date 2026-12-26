module

public import Gacs.Paper.Gap15.ClockWarmGate

/-! G · §16.4 → §20.2. A route ending at an actual body clock also pays a bounded tail after that observation. The terminal member need not survive Cut. Keep the six lower dwells used in the wide computation test. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {i : ℕ}


set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem surplus (s : Level) (room : Lift21.wideEnough ≤ s.plan.R)
    (cost : 2*d ≤ s.plan.R*s.Q)
    (span : k ≤ s.U + bridgeLimit s)
    (near : l ≤ 2*s.Q) :
    p₁*k + Seventeen.linkPrice*l + d + bridgeLimit s + 6 < hiFactor s.plan.R s.n := by
  have b := (period_factors s.plan.large s.n).2
  rw [Twelve.elapsed] at b
  change _ = _ + s.plan.R*s.Q at b
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10^16 ≤ Lift21.wideEnough).trans room)
  have q := (stages s).1
  unfold bridgeLimit at span ⊢
  norm_num [Seventeen.linkPrice,p₁,p₀] at b pay ⊢
  omega

theorem tail_bound (room : Lift21.wideEnough ≤ j.s.plan.R)
    (timed : Timed j.r j.h u q k d) (cost : 2*d ≤ j.s.plan.R*j.s.Q)
    (span : age j.r j.h q k ≤ j.s.U + bridgeLimit j.s)
    (near : radius j.r j.h q ≤ 2*j.s.Q)
    (last : v ≤ q.t + (bridgeLimit j.s:Time)*j.s.high) :
    v+6*j.s.high < u+j.s.next.high := by
  obtain ⟨c,price,path⟩ := timed
  have small : slope j.r j.h q k + c + bridgeLimit j.s + 6 < hiFactor j.s.plan.R j.s.n :=
    surplus j.s room ((Nat.mul_le_mul_left _ price).trans cost) span near
  have f := Twenty.timeline j.r j.h path
  refine lt_of_le_of_lt (add_le_add_left (last.trans (add_le_add_left f _)) _) ?_
  rw [add_assoc u,add_assoc,← add_mul,← add_mul]
  change _ < u+↑(Eleven.upper j.s.plan.R (j.s.n+1))
  rw [Eleven.upper,mul_comm (Eleven.upper j.s.plan.R j.s.n),Nat.cast_mul]
  apply add_lt_add_right
  have z := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  exact mul_lt_mul_of_pos_right (by exact_mod_cast small) z

end Stage

end
end Gacs.Paper.Frontier
