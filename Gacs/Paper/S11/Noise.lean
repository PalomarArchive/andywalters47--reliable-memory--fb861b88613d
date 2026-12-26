module

public import Gacs.Paper.S11.Periods

/-! The error recursion (11.8) after the support correction.
An entrywise perturbation η costs 4η for bottom restoration
and η for coin bias. The actual upper time ratio in (11.5)
can exceed U′, so we choose cDam = (2·338)². -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open BigOperators

def area (R : ℕ) [Band R] (n : ℕ) : ℝ := (Q R n:ℝ) * U R n
def weight (R : ℕ) [Band R] (n : ℕ) : ℝ := R * area R n
def cDam : ℝ := 676^2
def allowance (R : ℕ) : ℝ := cDam * ((R:ℝ)^3)^5

def error (R : ℕ) [Band R] (η : ℝ) : ℕ → ℝ
  | 0 => 4*η
  | n+1 => cDam * (area R n * error R η n)^2

def workError (R : ℕ) [Band R] (η : ℝ) (n : ℕ) := 4 * area R n * error R η n
def bias (R : ℕ) [Band R] (η : ℝ) (n : ℕ) := η + ∑ j ∈ Finset.range n, workError R η j

def normalized (R : ℕ) [Band R] (η : ℝ) (n : ℕ) :=
  allowance R * weight R n ^ 5 * error R η n

variable {R : ℕ} [τ : Band R] (r : 23 ≤ R) {η : ℝ} (e : 0 < η) (n : ℕ)

/-- The full Qₖ U′ₖ includes any additional scheduled
ticks per unit length of the colony. -/
theorem area_eq : area R n = (Q R n:ℝ)^2 * (R * (P R n:ℝ) + τ.extra n) := by
  unfold area U overhead
  push_cast
  ring

/-- The accumulated randomization error grows precisely
by the next work-period error charge. -/
theorem bias_step (R : ℕ) [Band R] (η : ℝ) (n : ℕ) :
    bias R η (n+1) = bias R η n + workError R η n := by
  rw [bias,bias,Finset.sum_range_succ,add_assoc]

include r

/-- Every nominal area is at least one. -/
theorem area_ge : 1 ≤ area R n := by
  rw [area_eq]
  obtain ⟨q,p⟩ := base_factors r n
  apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (show 1 ≤ Q R n by omega)))
  refine le_trans (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ R by omega))
    (by exact_mod_cast (show 1 ≤ P R n by omega))) (le_add_of_nonneg_right (by positivity))

omit r in
/-- The increase in Qₖ U′ₖ per level is at most R³ for
both the printed and adjusted packet denominators. -/
theorem area_next : area R (n+1) ≤ (R:ℝ)^3 * area R n := by
  rw [area_eq,area_eq,show Q R (n+1) = R*Q R n from pow_succ' _ _]
  have l : (P R (n+1):ℝ) ≤ (R:ℝ) * P R n := by exact_mod_cast τ.growth n
  have e : (τ.extra (n+1):ℝ) ≤ (R:ℝ) * τ.extra n := by exact_mod_cast τ.extraGrowth n
  push_cast
  calc
    _ ≤ ((R:ℝ)*Q R n)^2 * (R * ((R:ℝ)*P R n) + R * (τ.extra n:ℝ)) := by gcongr
    _ = _ := by ring

/-- The numerical factor in (11.17) dominates the nominal
area and one. -/
theorem weight_ge : 1 ≤ weight R n ∧ area R n ≤ weight R n := by
  have a := area_ge r n
  have l : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have b := le_mul_of_one_le_left (show 0 ≤ area R n by linarith) l
  exact ⟨a.trans b,b⟩

omit τ in
/-- The fixed normalization factor pays for arbitrarily
many changes of level with room for the coin-error sum. -/
theorem allowance_ge : 1 ≤ allowance R ∧ 100*(R:ℝ)^2 ≤ allowance R := by
  have p : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have a : 1 ≤ (R:ℝ)^2 := one_le_pow₀ p
  have t : (R:ℝ)^2 ≤ (R:ℝ)^3 := pow_le_pow_right₀ p (by decide)
  have g : (R:ℝ)^3 ≤ ((R:ℝ)^3)^5 :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ (by linarith) (by decide : 1 ≤ 5))
  unfold allowance cDam
  constructor <;> linarith

include e

/-- All three costs are strictly positive for a positive
bottom noise level. -/
theorem positive : 0 < error R η n ∧ 0 < workError R η n ∧ 0 < normalized R η n := by
  have a : 0 < area R n := zero_lt_one.trans_le (area_ge r n)
  have f : 0 < error R η n := by
    clear a
    induction n with
    | zero => rw [error]; positivity
    | succ n ih =>
      have b : 0 < area R n := zero_lt_one.trans_le (area_ge r n)
      rw [error,cDam]
      positivity
  have b : 0 < allowance R := zero_lt_one.trans_le (allowance_ge r).1
  have g : 0 < weight R n := zero_lt_one.trans_le (weight_ge r n).1
  exact ⟨f,by unfold workError; positivity,by unfold normalized; positivity⟩

/-- Crucial quadratic step. The normalized charge squares
or decreases faster, despite growing space and time ratios. -/
theorem squares : normalized R η (n+1) ≤ (normalized R η n)^2 := by
  have V := weight_ge r n
  have z : 0 ≤ allowance R := zero_le_one.trans (allowance_ge r).1
  have g : 0 ≤ weight R n := zero_le_one.trans V.1
  have a : 0 ≤ area R n := zero_le_one.trans (area_ge r n)
  have h : weight R (n+1) ≤ (R:ℝ)^3*weight R n := by
    unfold weight
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (area_next (R:=R) n) (by positivity)
  have k : 0 ≤ weight R (n+1) := zero_le_one.trans (weight_ge r _).1
  have b := (positive r e n).1
  have c : 0 ≤ cDam := by unfold cDam; positivity
  simp only [normalized,error]
  calc
    _ ≤ allowance R * ((R:ℝ)^3*weight R n)^5 *
        (cDam * (weight R n*error R η n)^2) := by gcongr; exact V.2
    _ = allowance R^2 * error R η n^2 * weight R n^7 := by unfold allowance; ring
    _ ≤ allowance R^2 * error R η n^2 * weight R n^10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ V.1 (by decide)) (by positivity)
    _ = _ := by ring

end
end Gacs.Paper.Eleven


