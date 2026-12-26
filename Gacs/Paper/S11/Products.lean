module

public import Gacs.Paper.S11.PacketChecks
public import Gacs.Paper.S11.Exponent

/-! Formula (11.18) and the actual cumulative periods
required by (12.2)–(12.3). Preserve the nominal example
for comparison with the printed product on pp.112,219. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

def nominal (R : ℕ) [Band R] (n : ℕ) := ∏ i ∈ Finset.range n, U R i

/-- The square of the body size is R^(k(k+1)−2).
Squaring avoids division of exponents. -/
theorem body1118 (R n : ℕ) : B R n ^ 2 = R ^ (n*(n+3)) := by
  induction n with
  | zero => simp [B]
  | succ n ih =>
    rw [B,mul_pow,ih,Q,← pow_mul,← pow_add]
    congr 1
    ring

/-- Both scheduled and nominal cumulative times lie
between the stated lower and upper period limits. -/
theorem brackets {R : ℕ} [Band R] (r : 23 ≤ R) (n : ℕ) :
    lower R n ≤ nominal R n ∧ nominal R n ≤ upper R n := by
  induction n with
  | zero => simp [lower,upper,nominal]
  | succ n ih =>
    have l := large_factors r n
    rw [lower,upper,nominal,Finset.prod_range_succ]
    exact ⟨Nat.mul_le_mul ih.1 l.2.1,Nat.mul_le_mul ih.2 l.2.2.1⟩

/-- In the printed example with w=1/(Rk²) each factor
U′ includes two powers of R besides Q. Thus the product
needs 2(k−1) in the extra exponent of (11.18). -/
theorem product1118 {R : ℕ} (r : 23 ≤ R) (n : ℕ) :
    @nominal R (printed r) n = B R n * R^(2*n) * n.factorial^2 := by
  induction n with
  | zero => simp [B,nominal]
  | succ n ih =>
    rw [nominal,Finset.prod_range_succ,← nominal,ih,(factors r n).1,B,
      Nat.factorial_succ,Nat.mul_succ,pow_add,Q]
    ring

variable (f : Layout) (n : ℕ)

def funded := 132*(2*f.K+1) + 1717 ≤ f.R

/-- The actual upper period ratio, including the
additional RQ of (11.5), is at most R^(2k+4). -/
theorem upper_factor (paid : funded f) :
    hiFactor f.R n ≤ f.R^(2*n+6) := by
  have p := (lengths f n).2.1
  have q := (lengths f (n+1)).2.2.1
  have h : 1716 + f.R ≤ 1717 * (f.R * P f.R (n+1)) := by
    have := Nat.le_mul_of_pos_right f.R q
    omega
  have l : 132*(2*f.K+1)*f.R*P f.R (n+1) + 1716 + f.R ≤
      f.R^2 * P f.R (n+1) := by
    have := Nat.mul_le_mul_right (f.R * P f.R (n+1)) paid
    linarith
  rw [(period_factors f.large n).2,charge]
  calc
    _ ≤ f.R^2 * P f.R (n+1) * Q f.R n := by
      convert Nat.mul_le_mul_right (Q f.R n) l using 1
      ring
    _ ≤ f.R^2 * f.R^(n+2) * Q f.R n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f.bounded _))
    _ = _ := by unfold Q; ring

/-- The cumulative upper period has a quadratic exponent
in the level, even after charging all extra stages. -/
theorem upper_period (paid : funded f) : upper f.R n ≤ f.R^(n*(n+5)) := by
  induction n with
  | zero => simp [upper]
  | succ n ih =>
    rw [upper]
    exact (Nat.mul_le_mul ih (upper_factor f n paid)).trans_eq (by rw [← pow_add]; ring)

/-- The squared area overhead stays below R^(17k)
for any constant prefactor at most R. -/
theorem area_overhead {C : ℝ} (paid : funded f) (limit : C ≤ f.R) :
    C * area f.R n ^ 2 ≤ (f.R:ℝ)^(17*(n+1)) := by
  have h := (large_factors f.large n).2.2.1.trans (upper_factor f n paid)
  have u : (U f.R n:ℝ) ≤ (f.R:ℝ)^(2*n+6) := by exact_mod_cast h
  have q : (Q f.R n:ℝ) = (f.R:ℝ)^(n+2) := by simp [Q]
  have p : (1:ℝ) ≤ f.R := by exact_mod_cast (lengths f n).2.1
  unfold area
  rw [q]
  calc
    _ ≤ (f.R:ℝ) * ((f.R:ℝ)^(n+2) * (f.R:ℝ)^(2*n+6))^2 := by gcongr
    _ = (f.R:ℝ)^(6*n+17) := by ring
    _ ≤ _ := pow_le_pow_right₀ p (by omega)

end
end Gacs.Paper.Eleven
