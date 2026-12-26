module

public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.HueToll

/-! §§11.6, 21.12. The chosen layout leaves room: with R = 210*a^5 a work period U is far shorter than Q sweeps of Q ages.
The general parameter class only gives R*P(n) up to Q, which would not pay for a crude count of the front. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve
noncomputable section

/-- In any layout with R = 210*a^5: the period in units of Q is at most Q/(a^3) up to the program constant K. -/
theorem Layout.period_room (f : Layout) (rate : f.R = 210*f.a^5) (n : ℕ) :
    210*f.a^3*(U f.R n) ≤ 132*(2*f.K+14)*(Q f.R n*Q f.R n) := by
  have a1 : 0 < f.a := by have := f.wide; omega
  have key : 210*f.a^3*(f.R*P f.R (n+1)) ≤ Q f.R n := by
    rw [(pack_eq f n).2,(pack_eq f n).1]
    have grow : f.a^n ≤ f.R^n := Nat.pow_le_pow_left f.bounded n
    calc
      210*f.a^3*(f.R*(f.a*f.a^(n+1))) = f.R*(210*f.a^5)*f.a^n := by ring
      _ = f.R*f.R*f.a^n := by rw [←rate]
      _ ≤ f.R*f.R*f.R^n := Nat.mul_le_mul_left _ grow
      _ = Q f.R n := by unfold Q; ring
  have small : 210*f.a^3 ≤ Q f.R n := by
    refine le_trans ?_ key
    refine Nat.le_mul_of_pos_right _ (Nat.mul_pos (by have := f.large; omega) ?_)
    rw [(pack_eq f (n+1)).1]; positivity
  rw [charge]
  calc
    _ = 132*((2*f.K+1)*(210*f.a^3*(f.R*P f.R (n+1)))+13*(210*f.a^3))*Q f.R n := by ring
    _ ≤ 132*((2*f.K+1)*Q f.R n+13*Q f.R n)*Q f.R n := by gcongr
    _ = _ := by ring

set_option exponentiation.threshold 6000 in
/-- For the installed receiver, at every level: 2^400 periods fit into Q sweeps of Q ages. -/
theorem receiver_room (g : Goal) (n : ℕ) :
    let f := (Assembly.receiver.design g).plan
    2^400*(U f.R n) ≤ Q f.R n*Q f.R n := by
  intro f
  have rate : f.R = 210*f.a^5 := (Ribbon.receiver305 g).scale.rate
  have cost : f.K = 2^46 := (Ribbon.receiver305 g).cost
  have wide : Lift21.wideEnough ≤ f.R := Assembly.receiver.room g
  have a0 : 2^160 ≤ f.a := by
    by_contra! low
    have up : f.a^5 < (2^160)^5 := Nat.pow_lt_pow_left low (by decide)
    have big : 210*(2^160)^5 ≤ Lift21.wideEnough := by
      norm_num [Lift21.wideEnough,Lift21.epochs,SelfOrg.C₁,SelfOrg.C₂,Twelve.span₀]
    rw [rate] at wide
    omega
  have cube : (2^160)^3 ≤ f.a^3 := Nat.pow_le_pow_left a0 3
  have main := Layout.period_room f rate n
  rw [cost] at main
  have pay : 132*(2*2^46+14)*2^400 ≤ 210*f.a^3 :=
    le_trans (by norm_num) (Nat.mul_le_mul_left 210 cube)
  have pos : 0 < 132*(2*2^46+14) := by norm_num
  refine Nat.le_of_mul_le_mul_left ?_ pos
  calc
    _ = 132*(2*2^46+14)*2^400*U f.R n := by ring
    _ ≤ 210*f.a^3*U f.R n := Nat.mul_le_mul_right _ pay
    _ ≤ _ := main

#print axioms Layout.period_room
#print axioms receiver_room
end
end Gacs.Paper.Frontier
