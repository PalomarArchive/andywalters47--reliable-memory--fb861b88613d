module

public import Gacs.Paper.S11.Periods
public import Gacs.Paper.S11.Capacity

/-! Integer factors for the printed field and colony
packet scheme on pp.179–181. Board #4054 and #4055.
K is the constant of (12.3). h measures the total
nonpayload allowance in units of a payload field packet.
No numerical value of either is presumed sufficient for
the implementation. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

structure Layout where
  R : ℕ
  a : ℕ
  K : ℕ
  h : ℕ
  large : 23 ≤ R
  wide : 9 ≤ a
  bounded : a ≤ R
  ample : a^3*(a+1) ≤ R
  aligned : 210*a^2 ∣ R
  positive : 0 < K
  nonempty : 1 ≤ h
  narrow : h ≤ a

instance assigned (f : Layout) : Band f.R := scheduled f.wide f.bounded f.K

/-- Given the constants h, K and an arbitrarily large
minimum R, one can choose the integral packet parameters
at fixed a. -/
theorem choose_layout (a K h M : ℕ) (w : 9 ≤ a) (p : 0 < K) (s : 1 ≤ h) (b : h ≤ a) :
    ∃ f : Layout, f.a = a ∧ f.K = K ∧ f.h = h ∧ M ≤ f.R := by
  let R := 210*a^3*(a+1+M+23)
  have ap : 0 < a := by omega
  have v : 0 < 210*a^3 := by positivity
  have z : a+1+M+23 ≤ R := Nat.le_mul_of_pos_left _ v
  have hR : a^3*(a+1) ≤ R :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (by omega)
  have dvd : 210*a^2 ∣ R := ⟨a*(a+1+M+23),by unfold R; ring⟩
  exact ⟨⟨R,a,K,h,by omega,w,by omega,hR,dvd,p,s,b⟩,
    rfl,rfl,rfl,show M ≤ R by omega⟩

variable (f : Layout) (n : ℕ)

/-- The denominator at level k and its successor have
ratio a. -/
theorem pack_eq : P f.R n = f.a^(n+1) ∧ P f.R (n+1) = f.a * P f.R n :=
  ⟨rfl,pow_succ' _ _⟩

/-- The combined length of the phases of (12.3) is
charged in full at delay 132 in (12.2). -/
theorem charge :
    U f.R n = 132 * (((2*f.K+1)*f.R*P f.R (n+1) + 9 + 4)*Q f.R n) := by
  rw [U,overhead,(pack_eq f n).2,(pack_eq f n).1]
  change _ + _*((132*(2*f.K+1)*f.a-1)*f.R*f.a^(n+1) + 1716) = _
  have p : 0 < f.a := Nat.lt_of_lt_of_le (by decide) f.wide
  have l : 0 < 132*(2*f.K+1)*f.a := by positivity
  have eq := Nat.sub_add_cancel l
  calc
    _ = 132 * ((2*f.K+1)*f.R*(f.a*f.a^(n+1)) + 9 + 4)*Q f.R n := by
      have t := congrArg (fun m => m * f.R * f.a^(n+1) * Q f.R n) eq
      linarith
    _ = _ := by ring

/-- The actual period strictly exceeds the nominal
illustration R Q P at every level. -/
theorem overrun : f.R * Q f.R n * P f.R n < U f.R n := by
  unfold U
  apply Nat.lt_add_of_pos_right
  have p : 0 < f.R := Nat.lt_of_lt_of_le (by decide) f.large
  have e : 0 < Band.extra f.R n := Nat.add_pos_right _ (by decide : 0 < 1716)
  exact Nat.mul_pos (pow_pos p _) e

/-- After clearing positive denominators this is
condition (11.15) at every level, including k=1. -/
theorem packet_space :
    f.R*(P f.R n + P f.R (n+1))*P f.R (n+1) ≤ Q f.R n := by
  induction n with
  | zero =>
    rw [(pack_eq f 0).2,(pack_eq f 0).1]
    change f.R*(f.a^(0+1)+f.a*f.a^(0+1))*(f.a*f.a^(0+1)) ≤ f.R^2
    convert Nat.mul_le_mul_left f.R f.ample using 1 <;> ring
  | succ n ih =>
    have l : f.a^2 ≤ f.R := (Nat.pow_le_pow_right (show 0 < f.a by have := f.wide; omega) (by decide : 2 ≤ 3)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans f.ample)
    rw [(pack_eq f (n+1)).2,(pack_eq f n).2]
    rw [(pack_eq f n).2] at ih
    convert Nat.mul_le_mul l ih using 1
    · ring
    · exact pow_succ' _ _

end
end Gacs.Paper.Eleven
