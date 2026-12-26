module

public import Gacs.Paper.S11.Frame

/-! Periods of the discrete application, (11.1)–(11.9).
The index n in Lean corresponds to k=n+1 in print. Here R
is a large integer. Both bottom period bounds equal one.
No rounding of storage fields is used in this calculation. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

class Band (R : ℕ) where
  pack : ℕ → ℕ
  lower : ∀ n, 9*(n+1)^2 ≤ pack n
  growth : ∀ n, pack (n+1) ≤ R*pack n
  extra : ℕ → ℕ
  extraGrowth : ∀ n, extra (n+1) ≤ R*extra n

@[instance_reducible] def printed {R : ℕ} (r : 23 ≤ R) : Band R where
  pack n := R*(n+1)^2
  lower _ := Nat.mul_le_mul_right _ (show 9 ≤ R by omega)
  growth n := by
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_right ((n+1)^2) (show 4 ≤ R by omega)
    nlinarith [Nat.zero_le n,Nat.zero_le (n^2)]
  extra := fun _ => 0
  extraGrowth _ := by simp

@[instance_reducible] def packets {R a : ℕ} (low : 9 ≤ a) (high : a ≤ R) : Band R where
  pack n := a^(n+1)
  lower n := by
    induction n with
    | zero => simpa using low
    | succ n ih =>
      rw [pow_succ]
      exact le_trans (by nlinarith [Nat.zero_le n,Nat.zero_le (n^2)] : 9*(n+1+1)^2 ≤ 9*(n+1)^2*9)
        (Nat.mul_le_mul ih low)
  growth n := by rw [pow_succ']; exact Nat.mul_le_mul_right _ high
  extra := fun _ => 0
  extraGrowth _ := by simp

/- This expression accounts for the entire work period
from (12.2)–(12.3), with the timing constants of #4055.
The term 1716 equals 132 × (9+4). -/
@[instance_reducible] def scheduled {R a : ℕ} (low : 9 ≤ a) (high : a ≤ R)
    (K : ℕ) : Band R where
  pack := (packets low high).pack
  lower := (packets low high).lower
  growth := (packets low high).growth
  extra n := (132*(2*K+1)*a-1)*R*a^(n+1) + 1716
  extraGrowth n := by
    rw [pow_succ,mul_add R]
    apply Nat.add_le_add
    · rw [← mul_assoc,mul_comm R (_ * _ ^ _)]
      exact Nat.mul_le_mul_left _ high
    · exact Nat.le_mul_of_pos_left _ (by omega)

def P (R : ℕ) [τ : Band R] (n : ℕ) := τ.pack n
def overhead (R : ℕ) [τ : Band R] (n : ℕ) := Q R n*τ.extra n
def U (R : ℕ) [Band R] (n : ℕ) := R*Q R n*P R n + overhead R n
def loFactor (R : ℕ) [Band R] (n : ℕ) := R*Q R n*(P R n-1) + overhead R n
def hiFactor (R : ℕ) [Band R] (n : ℕ) := R*Q R n*(P R n+1) + overhead R n

def B (R : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => B R n * Q R n

def lower (R : ℕ) [Band R] : ℕ → ℕ
  | 0 => 1
  | n+1 => lower R n * loFactor R n

def upper (R : ℕ) [Band R] : ℕ → ℕ
  | 0 => 1
  | n+1 => upper R n * hiFactor R n

def width (R : ℕ) [Band R] (n : ℕ) := 1 / (P R n : ℝ)

section Original
variable {R : ℕ} (r : 23 ≤ R)

/-- The reciprocal bandwidth has the denominator of (11.9). -/
theorem bandwidth (n : ℕ) : @width R (printed r) n = 1/((R:ℝ)*(n+1)^2) := by
  change 1 / ((R*(n+1)^2 : ℕ):ℝ) = _
  push_cast
  rfl

/-- The colony and time factors grow with the displayed
powers of R from p.110. -/
theorem factors (n : ℕ) : @U R (printed r) n = R^(n+4)*(n+1)^2 ∧
    Q R n * @U R (printed r) n = R^(2*n+6)*(n+1)^2 := by
  change R*Q R n*(R*(n+1)^2)+Q R n*0 = _ ∧ Q R n*(R*Q R n*(R*(n+1)^2)+Q R n*0) = _
  unfold Q
  rw [show 2*n+6 = n+2+(n+4) by omega,pow_add R (n+2)]
  simp only [pow_succ,mul_zero,add_zero]
  constructor <;> ring

end Original

variable {R : ℕ} [τ : Band R] (r : 23 ≤ R) (n : ℕ)
include r

/-- The colony size is at least R and every packet
denominator is at least nine. -/
theorem base_factors : R ≤ Q R n ∧ 9 ≤ P R n := by
  unfold Q P
  exact ⟨(pow_one R).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (n+1)^2)).trans (τ.lower n)⟩

/-- The two integer factors implement (11.5) exactly in the
form U′−RQ and U′+RQ. -/
theorem period_factors :
    loFactor R n + R*Q R n = U R n ∧ hiFactor R n = U R n + R*Q R n := by
  unfold loFactor U hiFactor
  have h : 1 ≤ P R n := by have := (base_factors r n).2; omega
  have l : R*Q R n*(P R n-1) + R*Q R n = R*Q R n*P R n := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h]
  rw [Nat.mul_add,mul_one]
  omega

/-- Both period ratios are at least 23 and the upper
ratio is at most twice U′. -/
theorem large_factors : 23 ≤ loFactor R n ∧ loFactor R n ≤ U R n ∧
    U R n ≤ hiFactor R n ∧ hiFactor R n ≤ 2*U R n := by
  obtain ⟨x,y⟩ := base_factors r n
  obtain ⟨l,h⟩ := period_factors r n
  have t : R ≤ R*Q R n*(P R n-1) := (Nat.le_mul_of_pos_right R (show 0 < Q R n by omega)).trans
    (Nat.le_mul_of_pos_right _ (show 0 < P R n-1 by omega))
  have p : R ≤ loFactor R n := t.trans (Nat.le_add_right _ _)
  omega

/-- All three physical scales are positive at every level. -/
theorem scales_pos : 0 < B R n ∧ 0 < lower R n ∧ 0 < upper R n := by
  induction n with
  | zero => exact ⟨Nat.one_pos,Nat.one_pos,Nat.one_pos⟩
  | succ n ih =>
    have q := (base_factors r n).1
    obtain ⟨l,u,g,_⟩ := large_factors r n
    exact ⟨Nat.mul_pos ih.1 (show 0 < Q R n by omega),
      Nat.mul_pos ih.2.1 (show 0 < loFactor R n by omega),
      Nat.mul_pos ih.2.2 (show 0 < hiFactor R n by omega)⟩

/-- The lower and upper dwell estimates never cross. -/
theorem ordered : lower R n ≤ upper R n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨_,a,b,_⟩ := large_factors r n
    exact Nat.mul_le_mul ih (a.trans b)

omit r in
/-- The full work period meets the stated lower
bound (11.16), without rounding an update count. -/
theorem work_period : (U R n : ℝ) ≥ R*(Q R n:ℝ)/width R n := by
  unfold U width
  push_cast
  rw [one_div,div_inv_eq_mul]
  exact le_add_of_nonneg_right (by positivity)

end
end Gacs.Paper.Eleven



