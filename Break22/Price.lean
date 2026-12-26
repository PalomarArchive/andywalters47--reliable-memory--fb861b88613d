module

public import Break22.Pin

/-! Pay the same timed route with two additional bridge charges. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
open Cradle.Glass (BreakCost)
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {i : ℕ}


set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem break_surplus (s : Level) (room : Lift21.wideEnough ≤ s.plan.R)
    (cost : 2*d ≤ s.plan.R*s.Q)
    (span : k ≤ s.U + bridgeLimit s)
    (near : l ≤ 2*s.Q) :
    p₁*k + Seventeen.linkPrice*l + d + 3*bridgeLimit s + 6 < hiFactor s.plan.R s.n := by
  have b := (period_factors s.plan.large s.n).2
  rw [Twelve.elapsed] at b
  change _ = _ + s.plan.R*s.Q at b
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10^16 ≤ Lift21.wideEnough).trans room)
  have q := (stages s).1
  unfold bridgeLimit at span ⊢
  norm_num [Seventeen.linkPrice,p₁,p₀] at b pay ⊢
  omega

theorem break_tail_bound (room : Lift21.wideEnough ≤ j.s.plan.R)
    (timed : Timed j.r j.h u q k d) (cost : 2*d ≤ j.s.plan.R*j.s.Q)
    (span : age j.r j.h q k ≤ j.s.U + bridgeLimit j.s)
    (near : radius j.r j.h q ≤ 2*j.s.Q)
    (last : v ≤ q.t + (bridgeLimit j.s:Time)*j.s.high) :
    v+6*j.s.high+2*BreakCost j.s < u+j.s.next.high := by
  obtain ⟨c,price,path⟩ := timed
  have small : slope j.r j.h q k + c + 3*bridgeLimit j.s + 6 < hiFactor j.s.plan.R j.s.n :=
    break_surplus j.s room ((Nat.mul_le_mul_left _ price).trans cost) span near
  have f := Twenty.timeline j.r j.h path
  have base := last.trans (add_le_add_left f _)
  have price' : v+6*j.s.high+2*BreakCost j.s ≤
      u+((slope j.r j.h q k+c+3*bridgeLimit j.s+6:ℕ):Time)*j.s.high := by
    apply le_trans (add_le_add_left (add_le_add_left base (6*j.s.high)) (2*BreakCost j.s))
    unfold BreakCost
    push_cast
    exact le_of_eq (by ring)
  apply lt_of_le_of_lt price'
  change _ < u+↑(Eleven.upper j.s.plan.R (j.s.n+1))
  rw [Eleven.upper,mul_comm (Eleven.upper j.s.plan.R j.s.n),Nat.cast_mul]
  apply add_lt_add_right
  have z := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  exact mul_lt_mul_of_pos_right (by exact_mod_cast small) z


set_option exponentiation.threshold 6000 in
theorem break_bridge_time (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) (a : Time) :
    clockDate s a (bridgeLimit s+1+bridgeLimit s+2*bridgeLimit s) ≤ a+s.next.high := by
  have pay := Nat.mul_le_mul_right s.Q
    ((by decide : 10^16 ≤ Lift21.wideEnough).trans room)
  have p := (period_factors s.plan.large s.n).2
  change _ = _ + s.plan.R*s.Q at p
  have q := (stages s).1
  have price : bridgeLimit s+1+bridgeLimit s+2*bridgeLimit s ≤ hiFactor s.plan.R s.n := by
    unfold bridgeLimit
    norm_num at pay
    omega
  change _ ≤ a+↑(Eleven.upper s.plan.R (s.n+1))
  rw [Eleven.upper,mul_comm (Eleven.upper s.plan.R s.n),Nat.cast_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr price) zero_le) _

theorem break_clock (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) (a b : Time)
    (hi : b+2*BreakCost s = a+s.next.high) :
    clockDate s a (bridgeLimit s+1+bridgeLimit s) ≤ b := by
  apply le_of_add_le_add_right (a:=2*BreakCost s)
  rw [hi]
  apply le_trans _ (break_bridge_time s room a)
  unfold clockDate BreakCost
  push_cast
  exact le_of_eq (by ring)

theorem break_four (s : Level) (room : Lift21.wideEnough ≤ s.plan.R) :
    4*BreakCost s ≤ s.next.high := by
  have bill := break_bridge_time s room 0
  rw [zero_add] at bill
  have first : clockDate s 0 (4*bridgeLimit s) ≤ s.next.high :=
    (clockDate_mono _ _ (by omega)).trans bill
  unfold clockDate at first
  rw [zero_add,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at first
  exact first

end Stage
end
end Gacs.Paper.Frontier
