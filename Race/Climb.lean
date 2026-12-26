module

public import Race.BlockTarget

/-! The shape of a block of growth: a climb through the scales with ever more spare rounds the further a
scale lies below the top, then one finish whose coins must all come out right. Its price is below one
by an amount which does not depend on the height or on the number of scales. -/

@[expose] public section

namespace Gacs.Paper.Lift21.Many
open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

/-- Round a at the scale which lies j below the top; the finish is the last round. -/
def climbAt (K C : ℕ) (j : Fin (K+1)) (a : Fin (C*(K+1))) : Fin ((K+1)*(C*(K+1))+1) :=
  (finProdFinEquiv (j,a)).castSucc

theorem climbAt_inj {K C : ℕ} {i j : Fin (K+1)} {a b : Fin (C*(K+1))}
    (h : climbAt K C i a = climbAt K C j b) : i = j ∧ a = b := by
  have := finProdFinEquiv.injective (Fin.castSucc_injective _ h)
  exact Prod.mk.inj this

/-- The rounds of one scale: `C*(j+1)` of them at the scale j below the top. -/
def tries (K C : ℕ) (j : Fin (K+1)) : Finset (Fin ((K+1)*(C*(K+1))+1)) :=
  (Finset.univ.filter fun a : Fin (C*(K+1)) => a.val < C*(j.val+1)).image (climbAt K C j)

/-- M coins in a climbing round, F in the finish. A block is ruined when every round of some scale fails, or the finish. -/
def climb (K C M F : ℕ) : Shape where
  rounds := (K+1)*(C*(K+1))+1
  coins := Fin.lastCases F fun _ => M
  ruin := insert {Fin.last _} (Finset.univ.image (tries K C))

theorem tries_card (K C : ℕ) (j : Fin (K+1)) : (tries K C j).card = C*(j.val+1) := by
  rw [tries,Finset.card_image_of_injective _ fun a b h => (climbAt_inj h).2]
  have le : C*(j.val+1) ≤ C*(K+1) := Nat.mul_le_mul_left _ (by omega)
  rw [Fin.card_filter_val_lt]
  omega

/-- The part of the price saved by the finish. -/
def edge (F : ℕ) : ℝ := (7/16)^F/2

theorem climb_price {K C M F : ℕ} (big : 4*(F+4)*4^M ≤ C) :
    (climb K C M F).price ≤ ENNReal.ofReal (1-edge F/2) := by
  set p := roundPrice M
  have p0 : 0 < p := roundPrice_pos M
  have e0 : 0 < edge F := by unfold edge; positivity
  have e1 : edge F ≤ 1/2 := by
    unfold edge; have : (7/16:ℝ)^F ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
  -- one scale at the top
  have one : p^C ≤ edge F/4 := by
    have a : p ≤ Real.exp (-((7/16)^M/2)) := by
      have := Real.add_one_le_exp (-((7/16:ℝ)^M/2)); unfold p roundPrice; linarith
    have b : p^C ≤ Real.exp (-(2*(F+4):ℝ)) := by
      calc p^C ≤ (Real.exp (-((7/16)^M/2)))^C := pow_le_pow_left₀ p0.le a _
        _ = Real.exp (-(C*((7/16)^M/2))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have c : (4*(F+4)*4^M:ℝ) ≤ C := by exact_mod_cast big
          have d : (1:ℝ) ≤ 4^M*(7/16)^M := by
            rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
          have q : (0:ℝ) < (7/16)^M := by positivity
          have := mul_le_mul_of_nonneg_right c q.le
          nlinarith [Nat.cast_nonneg (α := ℝ) F]
    refine b.trans ?_
    have h : Real.exp (-2) ≤ 7/16 := by
      have two : (4:ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (1:ℝ)
        have q : Real.exp 2 = Real.exp 1*Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    calc Real.exp (-(2*(F+4):ℝ)) = (Real.exp (-2))^(F+4) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (7/16)^(F+4) := pow_le_pow_left₀ (Real.exp_pos _).le h _
      _ ≤ _ := by unfold edge; rw [pow_add]; have : (0:ℝ) < (7/16)^F := by positivity
                  norm_num; linarith
  have x0 : 0 ≤ p^C := by positivity
  -- all scales
  have sum : ∑ j : Fin (K+1), p^(C*(j.val+1)) ≤ edge F/2 := by
    calc _ = p^C*∑ j ∈ Finset.range (K+1), (p^C)^j := by
          rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range (fun j => p^C*(p^C)^j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_add,mul_one,pow_add,pow_mul]; ring
      _ ≤ p^C*2 := by
          refine mul_le_mul_of_nonneg_left ?_ x0
          calc _ ≤ ∑ j ∈ Finset.range (K+1), (1/2:ℝ)^j :=
                Finset.sum_le_sum fun j _ => pow_le_pow_left₀ x0 (by linarith) _
            _ ≤ 2 := sum_geometric_two_le _
      _ ≤ _ := by linarith
  have coinsOf (j : Fin (K+1)) : ∏ r ∈ tries K C j, ENNReal.ofReal (roundPrice ((climb K C M F).coins r)) =
      ENNReal.ofReal (p^(C*(j.val+1))) := by
    rw [ENNReal.ofReal_pow p0.le,← tries_card K C j,← Finset.prod_const]
    refine Finset.prod_congr rfl fun r h => ?_
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    simp only [climb,climbAt,Fin.lastCases_castSucc]
    rfl
  unfold Shape.price blockPrice
  have top : (∏ r ∈ ({Fin.last _} : Finset (Fin ((K+1)*(C*(K+1))+1))),
      ENNReal.ofReal (roundPrice ((climb K C M F).coins r))) = ENNReal.ofReal (1-edge F) := by
    rw [Finset.prod_singleton]
    simp only [climb,Fin.lastCases_last]
    rfl
  have cpos : 0 < C := lt_of_lt_of_le (by positivity) big
  have inj : Function.Injective (tries K C) := fun i j h => by
    have := congrArg Finset.card h
    rw [tries_card,tries_card] at this
    exact Fin.ext (by simpa using Nat.eq_of_mul_eq_mul_left cpos this)
  set f : Finset (Fin ((K+1)*(C*(K+1))+1)) → ℝ≥0∞ := fun S =>
    ∏ r ∈ S, ENNReal.ofReal (roundPrice ((climb K C M F).coins r))
  calc ∑ S ∈ insert {Fin.last _} (Finset.univ.image (tries K C)), f S
      ≤ f {Fin.last _} + ∑ S ∈ Finset.univ.image (tries K C), f S := by
        by_cases h : {Fin.last _} ∈ Finset.univ.image (tries K C)
        · rw [Finset.insert_eq_of_mem h]; exact le_add_self
        · rw [Finset.sum_insert h]
    _ = ENNReal.ofReal (1-edge F) + ∑ j : Fin (K+1), ENNReal.ofReal (p^(C*(j.val+1))) := by
        rw [Finset.sum_image fun i _ j _ h => inj h]
        exact congrArg₂ (· + ·) top (Finset.sum_congr rfl fun j _ => coinsOf j)
    _ = ENNReal.ofReal (1-edge F + ∑ j : Fin (K+1), p^(C*(j.val+1))) := by
        rw [ENNReal.ofReal_add (by linarith) (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- N blocks are cheap enough as soon as N beats the exponent of the share. -/
theorem climb_power {K C M F N : ℕ} (big : 4*(F+4)*4^M ≤ C) {t : ℝ} (t0 : 0 < t)
    (enough : -Real.log t ≤ N*(edge F/2)) :
    (climb K C M F).price^N ≤ ENNReal.ofReal t := by
  have e1 : edge F ≤ 1/2 := by
    unfold edge; have : (7/16:ℝ)^F ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
  refine (pow_le_pow_left₀ zero_le (climb_price big) N).trans ?_
  rw [← ENNReal.ofReal_pow (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  have a : 1-edge F/2 ≤ Real.exp (-(edge F/2)) := by linarith [Real.add_one_le_exp (-(edge F/2))]
  calc _ ≤ (Real.exp (-(edge F/2)))^N := pow_le_pow_left₀ (by linarith) a _
    _ = Real.exp (-(N*(edge F/2))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr (by linarith)
    _ = t := Real.exp_log t0

end
end Gacs.Paper.Lift21.Many
#print axioms Gacs.Paper.Lift21.Many.climb_power
