module

public import Gacs.Paper.S11.StartupGrid

/-! #4867. Two fixed-window charges use the same table and the same
history. With A the §11 price, ordinary hits cost q A²/4. A startup
hit costs q A/2. At a step exactly half of its allowance pays the pair
test and half pays the retained point at the ordinary lower price. -/

@[expose] public section

namespace Gacs.Paper.Eleven
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
open Ten (countBound)

theorem startup_arithmetic {N A B q : ℝ} (large : 1 ≤ N) 
    (fund : N^2 * A^2 ≤ B) (qp : 0 < q) (unit : q ≤ 1) :
    (N*(q*A^2/4))^2 ≤ q*B^2/4 ∧ N*(q*A^2/4) ≤ q*B/4 ∧
    (N*(q*A/2))^2 ≤ q*B/4 := by
  have np := zero_le_one.trans large
  have lo : N*A^2 ≤ B :=
    (mul_le_mul_of_nonneg_right (by nlinarith : N ≤ N^2) (sq_nonneg A)).trans fund
  have single : N*(q*A^2/4) ≤ q*B/4 := by
    linarith only [mul_le_mul_of_nonneg_left lo qp.le]
  have sq : q^2 ≤ q := by nlinarith
  refine ⟨(pow_le_pow_left₀ (by positivity) single 2).trans ?_,single,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right (show q^2 ≤ 4*q by linarith)
      (sq_nonneg B)]
  · linarith only [mul_le_mul_of_nonneg_left fund qp.le,
      mul_le_mul_of_nonneg_right sq (by positivity : 0 ≤ N^2*A^2)]

variable {R : ℕ} [Band R] (r : 23 ≤ R) {u q : ℝ}

theorem startup_count (n : ℕ) (up : 0 < u) :
    1 ≤ countBound (step r n) ∧
    countBound (step r n)^2 * error R u n ^ 2 ≤ error R u (n+1) := by
  have eq : countBound (step r n) = 169*(Q R n:ℝ)*hiFactor R n := by
    rw [countBound,Ten.U,true_ratio,Nat.ceil_natCast]
    rfl
  rw [eq]
  have h : (hiFactor R n:ℝ) ≤ 2*U R n := by exact_mod_cast (large_factors r n).2.2.2
  have q1 : (1:ℝ) ≤ Q R n := by
    exact_mod_cast (show 1 ≤ Q R n from (by decide : 1 ≤ 23).trans (r.trans (base_factors r n).1))
  have h1 : (1:ℝ) ≤ hiFactor R n := by
    obtain ⟨a,b,c,_⟩ := large_factors r n
    exact_mod_cast (show 1 ≤ hiFactor R n by omega)
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by linarith) h1
  · have a := (positive r up n).1
    rw [error,← mul_pow,cDam,area,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (Q R n:ℝ)*error R u n),
      show 0 ≤ (Q R n:ℝ)*U R n*error R u n by positivity]

include r in
theorem startup_small (s : u ≤ threshold R) : u ≤ 1/4 := by
  have f := factor_ge r
  apply s.trans
  apply (div_le_iff₀ (show 0 < 8 * factor R ^ 8 by nlinarith [one_le_pow₀ f (n := 8)])).mpr
  linarith [one_le_pow₀ f (n := 8)]

theorem startupPrices : StartupPrices := by
  intro R _ r k Tr P u q up us qp qu near n
  induction n with
  | zero =>
    have base := Ten.base_restores near (by positivity)
    have first : size r 0 = Ten.bottomSize := (scales r).first
    rw [first,error]
    constructor
    · rw [show q*(4*u)^2/4 = 4*(q*u^2) by ring]
      exact base
    · intro c
      apply Seven.monotone (base c) (Set.Subset.refl _) (Set.Subset.refl _)
      apply ENNReal.ofReal_le_ofReal
      linarith only [show 0 ≤ q*u by positivity,
        mul_le_mul_of_nonneg_left (startup_small r us) (by positivity : 0 ≤ q*u)]
  | succ n ih =>
    have ap := (positive r up n).1
    have bp := (positive r up (n+1)).1
    obtain ⟨large,fund⟩ := startup_count r n up
    obtain ⟨ordinary,single,pair⟩ := startup_arithmetic large fund qp qu
    constructor
    · exact Ten.restore_step (step r n) ih.1
        ((Ten.cost_eq _ (by positivity)).le.trans (ENNReal.ofReal_le_ofReal ordinary))
    · rw [show q*error R u (n+1)/2 =
        q*error R u (n+1)/4 + q*error R u (n+1)/4 by ring]
      refine Ten.startup_step (step r n) ih.1 ih.2 ?_ (by positivity) (by positivity) single pair
      intro w p h
      by_cases ordinary : p ∈ Ten.lift (size r n) (size r (n+1)) (Ten.startup (scales r) Tr n w)
      · exact Or.inl ordinary
      refine Or.inr ((Ten.startup_late (scales r) Tr n w p ?_).mp h.1)
      change 1+10*(size r n).T ≤ -p.2
      linarith [(Ten.extra_date h ordinary).1,(size r n).period]

end
end Gacs.Paper.Eleven
