module

public import Gacs.Paper.Lift21.ScoreTarget

/-! §21.11. The price of one round with any number M of requested coins. The project has M = 4 and a
coin bias of 1/4096. Here the bias is any `e` with `M*e` small against `(7/16)^M`; the layout chosen
before the noise pays for it. The coins of a round may fall in one row or in many. -/

@[expose] public section

namespace Gacs.Paper.Lift21
open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section
open Seven (Process Paths Region Budget allocated covers Condition tossed region)

/-- What the bias must satisfy for M coins. -/
structure Fair (M : ℕ) (e : ℝ) : Prop where
  pos : 0 ≤ e
  small : 32*M*e ≤ (7/16)^M

/-- The numerical test of `stake_budget` for up to M coins. -/
theorem Fair.test {M : ℕ} {e : ℝ} (h : Fair M e) (k : ℕ) (le : k ≤ M) :
    ((2^k-1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (1/2+e))^k ≤ 1 - (1 - ENNReal.ofReal (9/16))^k := by
  have e' : (1 - ENNReal.ofReal (9/16) : ℝ≥0∞) = ENNReal.ofReal (7/16) := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have p := h.pos
  rw [e',← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have nat : ((2^k-1 : ℕ):ℝ) = 2^k-1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; norm_num
  rw [nat]
  rcases Nat.eq_zero_or_pos k with rfl|kp
  · simp
  have low : (7/16:ℝ)^M ≤ (7/16)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) le
  have kM : (k:ℝ) ≤ M := by exact_mod_cast le
  have ke : 32*(k:ℝ)*e ≤ (7/16)^k :=
    le_trans (by nlinarith) (h.small.trans low)
  have unit : (7/16:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- (1+2e)^k ≤ 1 + 4ke
  have grow : (1+2*e)^k ≤ 1+4*k*e := by
    have a : (1+2*e)^k ≤ Real.exp (2*k*e) := by
      calc (1+2*e)^k ≤ (Real.exp (2*e))^k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2*e)]) _
        _ = Real.exp (2*k*e) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have b := Real.exp_bound_div_one_sub_of_interval (x := 2*k*e) (by positivity) (by nlinarith)
    refine a.trans (b.trans ?_)
    rw [div_le_iff₀ (by nlinarith)]
    have : 0 ≤ (k:ℝ)*e := by positivity
    nlinarith
  -- (1/2)^k beats (7/16)^k by an eighth of the latter
  have gap : (9/8:ℝ)*(7/16)^k ≤ (1/2)^k := by
    have a : (1/2:ℝ)^k = (8/7)^k*(7/16)^k := by rw [← mul_pow]; norm_num
    rw [a]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (9/8:ℝ) ≤ (8/7)^1 := by norm_num
      _ ≤ (8/7)^k := pow_le_pow_right₀ (by norm_num) kp
  have half : (1/2:ℝ)^k ≤ (1/2+e)^k := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have both : (2:ℝ)^k*(1/2+e)^k = (1+2*e)^k := by rw [← mul_pow]; congr 1; ring
  have : (2^k-1)*(1/2+e)^k = (1+2*e)^k-(1/2+e)^k := by rw [sub_mul,both,one_mul]
  rw [this]
  nlinarith

end
end Gacs.Paper.Lift21
