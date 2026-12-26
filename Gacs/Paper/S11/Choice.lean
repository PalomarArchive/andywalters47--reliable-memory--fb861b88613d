module

public import Gacs.Paper.S11.Products

/-! Existence of the numerical choices used together in
§11. Keep an arbitrary lower cutoff and arbitrarily large
fixed margins over log R to support the growth estimates
required later in §21. This is a choice of constants only. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ)

/-- Even at the bottom the charged period contains
at least a² R Q k² steps. -/
theorem working_time :
    f.a^2 * (n+1)^2 * f.R * Q f.R n ≤ U f.R n := by
  have g : (n+1)^2 ≤ f.a^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact le_trans (by nlinarith [Nat.zero_le n,Nat.zero_le (n^2)] :
        (n+1+1)^2 ≤ (n+1)^2*9) (Nat.mul_le_mul ih f.wide)
  have b : f.a^2 * (n+1)^2 ≤ P f.R (n+1) := by
    rw [(pack_eq f (n+1)).1,show n+1+1 = 2+n by omega,pow_add]
    exact Nat.mul_le_mul_left _ g
  rw [charge]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b))
  have d : 1 ≤ 132*(2*f.K+1) := by omega
  have h := Nat.mul_le_mul_right (f.R * P f.R (n+1) * Q f.R n) d
  nlinarith [Nat.zero_le (Q f.R n)]

/-- The schedule with R=210a⁵ meets all integral shape
constraints and the upper duration condition, for sufficiently
large a depending on the fixed counts. -/
def polynomial (a K h : ℕ) (w : 9 ≤ a) (p : 0 < K) (s : 1 ≤ h) (b : h ≤ a) : Layout where
  R := 210*a^5
  a := a
  K := K
  h := h
  large := (by decide : 23 ≤ 210*9^5).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _))
  wide := w
  bounded := ((pow_one a).symm.le.trans
    (Nat.pow_le_pow_right (show 0 < a by omega) (by decide : 1 ≤ 5))).trans
    (Nat.le_mul_of_pos_left _ (by decide))
  ample := by
    have h : a+1 ≤ 210*a^2 := by nlinarith
    convert Nat.mul_le_mul_left (a^3) h using 1
    ring
  aligned := ⟨a^3,by ring⟩
  positive := p
  nonempty := s
  narrow := b

/-- Any fixed K, finite number m of bandwidth fields,
lower bound M on R and margin L over log R can be met
simultaneously. The margin is available at the first level. -/
theorem choose_all (K m M : ℕ) (p : 0 < K) (L : ℝ) (l : 0 ≤ L) :
    ∃ g : Layout, g.K = K ∧ 2*m ≤ g.h ∧ 2*g.h ≤ g.a ∧ M ≤ g.R ∧ funded g ∧
      L * Real.log g.R ≤ (g.a:ℝ)^2 := by
  obtain ⟨j,hj⟩ := exists_nat_gt (30*L)
  let a := j + 9 + 4*m + 2 + M + (132*(2*K+1)+1717)
  have w : 9 ≤ a := by unfold a; omega
  have u : 4*m+2 ≤ a := by unfold a; omega
  let g := polynomial a K (2*m+1) w p (by omega) (by omega)
  have h : a ≤ g.R := g.bounded
  have b : M ≤ a ∧ 132*(2*K+1)+1717 ≤ a ∧ j ≤ a := by unfold a; omega
  refine ⟨g,rfl,show 2*m ≤ 2*m+1 by omega,show 2*(2*m+1) ≤ a by omega,
    b.1.trans h,b.2.1.trans h,?_⟩
  change L * Real.log ((210*a^5:ℕ):ℝ) ≤ (a:ℝ)^2
  have t : (9:ℝ) ≤ a := by exact_mod_cast w
  have ap : 0 < (a:ℝ) := by linarith
  have b' : 30*L ≤ (a:ℝ) := hj.le.trans (by exact_mod_cast b.2.2)
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  have d : Real.log 210 + 5*Real.log a ≤ 30*(a:ℝ) := by
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 210),Real.log_le_self ap.le]
  exact (mul_le_mul_of_nonneg_left d l).trans (by
    rw [sq,mul_left_comm]
    linarith [mul_le_mul_of_nonneg_right b' ap.le])

end
end Gacs.Paper.Eleven
