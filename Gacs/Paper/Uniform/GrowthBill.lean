module

public import Gacs.Paper.Uniform.Allowance
public import Gacs.Paper.S11.Products

/-! I → Design.frame. Pay a cubic bound in the two binary
dimensions at every level by *one* constraint on R. This
estimate uses the actual charged §12 period, including the
extra recovery and launch time. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Eleven
noncomputable section

theorem positive (k : ℕ) : 1 ≤ count k := Nat.succ_pos _

theorem count_mono {a b : ℕ} (h : a ≤ b) : count a ≤ count b := by
  by_cases e : a = 0
  · subst a; exact positive b
  exact (Nat.log2_lt e).mpr (h.trans_lt (count_lt b))

theorem count_power {a b d : ℕ} (h : a ≤ b^d) (l : 0 < d) :
    count a ≤ d * count b := by
  by_cases e : a = 0
  · subst a; exact Nat.mul_pos l (positive b)
  apply (Nat.log2_lt e).mpr
  rw [mul_comm, pow_mul]
  exact h.trans_lt (Nat.pow_lt_pow_left (count_lt b) l.ne')

theorem level_price (s : Level) (paid : funded s.plan) :
    basis s+1 ≤ 5*(s.n+4)*count s.plan.R := by
  have t : s.next.U ≤ Eleven.U s.plan.R (s.n+1) := by
    have e := Twelve.elapsed s.next
    change Eleven.U s.plan.R (s.n+1) = _ at e
    rw [e]
    exact Nat.le_mul_of_pos_left _ (by decide)
  have k := t.trans ((large_factors s.plan.large _).2.2.1.trans
    (upper_factor s.plan _ paid))
  have q : s.next.Q ≤ s.next.U :=
    (Nat.le_mul_of_pos_left _ (lengths s.plan (s.n+1)).2.1).trans (scaled s.next)
  have y := count_power k (by omega)
  have z := (count_mono q).trans y
  have m := Nat.mul_le_mul_right (count s.plan.R) (show 1 ≤ s.n+4 by omega)
  unfold basis
  nlinarith [positive s.plan.R]

private theorem polynomial (k : ℕ) : (k+1)^3 ≤ 8*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases e : k < 3
    · interval_cases k <;> decide
    rw [pow_succ 2]
    have f : 4*(k+1+1) ≤ 5*(k+1) := by omega
    have t := Nat.pow_le_pow_left f 3
    rw [mul_pow,mul_pow] at t
    norm_num at t; omega

theorem log_cube {k : ℕ} (p : 0 < k) : (count k)^3 ≤ 8*k :=
  (polynomial _).trans (Nat.mul_le_mul_left _ (Nat.log2_self_le p.ne'))

theorem cube (s : Level) (paid : funded s.plan) :
    (basis s+1)^3 ≤ 64000 * s.plan.R^(s.n+1) := by
  have h : (s.n+4)^3 ≤ 64*s.plan.R^s.n := by
    have k := polynomial (s.n+3)
    rw [pow_add] at k
    have w := Nat.pow_le_pow_left (show 2 ≤ s.plan.R by have := s.plan.large; omega) s.n
    rw [show s.n+3+1 = s.n+4 by omega] at k
    norm_num at k
    omega
  calc
    _ ≤ (5*(s.n+4)*count s.plan.R)^3 := Nat.pow_le_pow_left (level_price s paid) _
    _ = 5^3*(s.n+4)^3*(count s.plan.R)^3 := by rw [mul_pow,mul_pow]
    _ ≤ 5^3*(64*s.plan.R^s.n)*(8*s.plan.R) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
        (log_cube (lengths s.plan s.n).2.1)
    _ = 64000 * s.plan.R^(s.n+1) := by rw [pow_succ]; ring

theorem all_levels (s : Level) (paid : funded s.plan) (c : ℕ)
    (h : c*64000 ≤ s.plan.R) : c*(basis s+1)^3 ≤ s.Q := by
  apply le_trans (Nat.mul_le_mul_left _ (cube s paid))
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ h).trans_eq (pow_succ' _ _).symm

end
end Gacs.Paper.Uniform.Fabric
