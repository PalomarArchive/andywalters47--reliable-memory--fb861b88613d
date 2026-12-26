module

public import Passage22.Pin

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
theorem passage_surplus (s : Level) (room : Lift21.wideEnough ≤ s.plan.R)
    (cost : 2*d ≤ s.plan.R*s.Q)
    (span : k ≤ s.U + bridgeLimit s)
    (near : l ≤ 2*s.Q) :
    p₁*k + Seventeen.linkPrice*l + d + bridgeLimit s + 10000000000000000000000000000000*s.Q + 6 < hiFactor s.plan.R s.n := by
  have b := (period_factors s.plan.large s.n).2
  rw [Twelve.elapsed] at b
  change _ = _ + s.plan.R*s.Q at b
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10^40 ≤ Lift21.wideEnough).trans room)
  have q := (stages s).1
  unfold bridgeLimit at span ⊢
  norm_num [Seventeen.linkPrice,p₁,p₀] at b pay ⊢
  omega

theorem passage_tail_bound (room : Lift21.wideEnough ≤ j.s.plan.R)
    (timed : Timed j.r j.h u q k d) (cost : 2*d ≤ j.s.plan.R*j.s.Q)
    (span : age j.r j.h q k ≤ j.s.U + bridgeLimit j.s)
    (near : radius j.r j.h q ≤ 2*j.s.Q)
    (last : v ≤ q.t + (bridgeLimit j.s:Time)*j.s.high) :
    v+6*j.s.high+10000000000000000000000000000000*halfRead j.s < u+j.s.next.high := by
  obtain ⟨c,price,path⟩ := timed
  have small : slope j.r j.h q k + c + bridgeLimit j.s + 10000000000000000000000000000000*j.s.Q + 6 < hiFactor j.s.plan.R j.s.n :=
    passage_surplus j.s room ((Nat.mul_le_mul_left _ price).trans cost) span near
  have f := Twenty.timeline j.r j.h path
  have base := last.trans (add_le_add_left f _)
  have price' : v+6*j.s.high+10000000000000000000000000000000*halfRead j.s ≤
      u+((slope j.r j.h q k+c+bridgeLimit j.s+10000000000000000000000000000000*j.s.Q+6:ℕ):Time)*j.s.high := by
    apply le_trans (add_le_add_left (add_le_add_left base (6*j.s.high)) (10000000000000000000000000000000*halfRead j.s))
    unfold halfRead
    push_cast
    exact le_of_eq (by ring)
  apply lt_of_le_of_lt price'
  change _ < u+↑(Eleven.upper j.s.plan.R (j.s.n+1))
  rw [Eleven.upper,mul_comm (Eleven.upper j.s.plan.R j.s.n),Nat.cast_mul]
  apply add_lt_add_right
  have z := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  exact mul_lt_mul_of_pos_right (by exact_mod_cast small) z


set_option exponentiation.threshold 6000 in
theorem passage_bridge_time (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) (a : Time) :
    clockDate s a (bridgeLimit s+1+bridgeLimit s+10000000000000000000000000000000*s.Q) ≤ a+s.next.high := by
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10^40 ≤ Lift21.wideEnough).trans room)
  have p := (period_factors s.plan.large s.n).2
  change _ = _ + s.plan.R*s.Q at p
  have q := (stages s).1
  have price : bridgeLimit s+1+bridgeLimit s+10000000000000000000000000000000*s.Q ≤ hiFactor s.plan.R s.n := by
    unfold bridgeLimit
    norm_num at pay
    omega
  change _ ≤ a+↑(Eleven.upper s.plan.R (s.n+1))
  rw [Eleven.upper,mul_comm (Eleven.upper s.plan.R s.n),Nat.cast_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr price) zero_le) _

theorem passage_clock (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) (a b : Time)
    (hi : b+10000000000000000000000000000000*halfRead s = a+s.next.high) :
    clockDate s a (bridgeLimit s+1+bridgeLimit s) ≤ b := by
  apply le_of_add_le_add_right (a:=10000000000000000000000000000000*halfRead s)
  rw [hi]
  apply le_trans _ (passage_bridge_time s room a)
  unfold clockDate halfRead
  push_cast
  exact le_of_eq (by ring)

set_option exponentiation.threshold 6000 in
theorem passage_room (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) :
    10000000000000000000000000000000000000000*halfRead s ≤ s.next.high := by
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10000000000000000000000000000000000000000 ≤ Lift21.wideEnough).trans room)
  have p := (period_factors s.plan.large s.n).2
  change _ = _ + s.plan.R*s.Q at p
  have price : 10000000000000000000000000000000000000000*s.Q ≤ hiFactor s.plan.R s.n := by omega
  change _ ≤ (Eleven.upper s.plan.R (s.n+1):Time)
  rw [Eleven.upper,mul_comm (Eleven.upper s.plan.R s.n),Nat.cast_mul]
  unfold halfRead
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast price) zero_le

end Stage
end
end Gacs.Paper.Frontier
