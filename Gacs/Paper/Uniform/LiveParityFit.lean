module

public import Gacs.Paper.Uniform.LiveParityHeight

/-! §19.1. Bound actual evaluation-point and spread requirements
on the same level. These amounts include all displaced check
rows in the normalized work array. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


open Twelve
namespace Height
variable (s : Level) (ok : Scale s.plan r)

theorem extent (s : Level) : s.plan.a*Live.span s = s.Q := by
  rw [Live.span,← Nat.mul_assoc,← step]
  exact (Eleven.integral_track s.plan s.n).1

theorem ratio (s : Level) : 9*Live.span s ≤ s.Q :=
  (Nat.mul_le_mul_right _ s.plan.wide).trans_eq (extent s)

theorem small_power (a : ℕ) (b : 2 ≤ a) (n : ℕ) : n+2 ≤ 2*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← Nat.mul_assoc]
    exact (show n+1+2 ≤ 2*a^n*2 by omega).trans (Nat.mul_le_mul_left _ b)

include ok

theorem points : s.Q < 2^RS.width (degree s r) := by
  have w := s.plan.wide
  have a : s.plan.a < 2^s.plan.a := Nat.lt_two_pow_self
  have l : s.plan.R ≤ 2^(13*s.plan.a) := by
    rw [ok.rate]
    have g := Nat.mul_le_mul (by decide : 210 ≤ 2^8) (Nat.pow_le_pow_left a.le 5)
    rw [← pow_mul,← pow_add] at g
    exact g.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h : 13*s.plan.a*(s.n+2) < 54*s.P := by
    have k := Nat.mul_le_mul_right s.plan.a (small_power s.plan.a (by omega) s.n)
    rw [show s.P = s.plan.a^(s.n+1) from (Eleven.pack_eq _ _).1,pow_succ]
    have p : 0 < s.plan.a^s.n * s.plan.a := by positivity
    rw [Nat.mul_assoc] at k
    rw [Nat.mul_assoc,Nat.mul_comm s.plan.a]
    omega
  rw [width s ok,Level.Q,Eleven.Q]
  have g := Nat.pow_le_pow_left l (s.n+2)
  rw [← pow_mul] at g
  exact g.trans_lt (Nat.pow_lt_pow_right (by decide) h)

theorem twice : columns s = 2*half s := by
  rw [half_exact s ok,length s ok,count_exact s ok]

theorem spread_eq : Live.span s = 2*(count s*(s.P*(54*s.P))) := by
  rw [Live.span,twice s ok,length s ok]
  ring

theorem place : (count s+8)*(s.P*(54*s.P)) ≤ s.Q := by
  have h := long s ok
  have y := few s
  have a := Nat.mul_le_mul_right (s.P*(54*s.P)) (show count s+8 ≤ 2*count s by omega)
  rw [Nat.mul_assoc 2] at a
  exact a.trans ((spread_eq s ok).symm.le.trans (thick s))

theorem room : count s + 2*4 + 1 ≤ 2^RS.width (degree s r) := by
  have h := (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pos s)
    (Nat.mul_pos (by decide : 0 < 54) (pos s)))).trans (place s ok)
  exact Nat.succ_le_of_lt (h.trans_lt (points s ok))

theorem mail : Twenty.mailCount s*Live.span s ≤ s.Q/2 := by
  have h : 2*Twenty.mailCount s ≤ s.plan.a :=
    (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans ok.spare
  rw [Nat.le_div_iff_mul_le (by decide),Nat.mul_comm _ 2,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ h).trans_eq (extent s)

theorem even : Twenty.mailCount s*Live.span s = checks s * (54*s.P) := by
  have h : 54*s.P ∣ Twenty.mailCount s*Live.span s := by
    rw [spread_eq s ok]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
  rw [checks,Nat.div_mul_cancel h]

theorem header : (checks s+8)*(54*s.P) ≤ s.Q := by
  have a : 8*(54*s.P) ≤ Live.span s := by
    have h := long s ok
    have y := few s
    have b := Nat.mul_le_mul_right (54*s.P) (show 8 ≤ count s by omega)
    rw [← length s ok] at b
    apply b.trans
    rw [Live.span,twice s ok]
    exact (show half s ≤ 2*half s by omega).trans (Nat.le_mul_of_pos_left _ (pos s))
  have x := ratio s
  have m := mail s ok
  rw [Nat.add_mul,← even s ok]
  omega

theorem header_room : checks s + 2*4 + 1 ≤ 2^RS.width (degree s r) := by
  have h := (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0 < 54)
    (pos s))).trans (header s ok)
  exact Nat.succ_le_of_lt (h.trans_lt (points s ok))

end Height


end
end Gacs.Paper.Uniform.Live.Parity

