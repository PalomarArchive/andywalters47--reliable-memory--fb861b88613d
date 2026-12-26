module

public import Race.Count
public import Race.Demand

/-! §21.11. The numbers: coins, rounds and the length of a block, all fixed before anything else, and the calendar of the blocks. -/

@[expose] public section

namespace Gacs.Paper.Lift21.Many
open Eleven SelfOrg

/-- A small power of 7/16 is paid by the constant part of the speed. -/
theorem paid_by {N X F : ℕ} (h : 2*F+X ≤ N) : (2:ℝ)^X ≤ 2^N*(7/16)^F := by
  have h1 : (1/4:ℝ)^F ≤ (7/16)^F := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (2:ℝ)^(2*F+X) ≤ 2^N := pow_le_pow_right₀ (by norm_num) h
  have h3 : (2:ℝ)^(2*F+X)*(1/4)^F = 2^X := by
    rw [pow_add,pow_mul,mul_right_comm,←mul_pow]; norm_num
  calc (2:ℝ)^X = 2^(2*F+X)*(1/4)^F := h3.symm
    _ ≤ 2^N*(1/4)^F := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem spare_big {N : ℕ} (h : N ≤ 2^200) : (2:ℝ)^N ≤ speed := by
  have h1 : (2:ℝ)^N ≤ spare := by unfold spare; exact pow_le_pow_right₀ one_le_two h
  have h2 : (0:ℝ) ≤ 2306*ticks := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  exact h1.trans (le_add_of_nonneg_left h2)

theorem speed_big {X F : ℕ} (h : 2*F+X ≤ 2^200) : (2:ℝ)^X ≤ speed*(7/16)^F :=
  (paid_by le_rfl).trans (mul_le_mul_of_nonneg_right (spare_big h) (by positivity))
end Gacs.Paper.Lift21.Many

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
namespace Spot
open Lift21.Many (speed_big edge)

/-- The coins of a climbing round, paid for by the many rounds at each scale. -/
theorem many_rounds {J M F : ℕ} (h : 1+75+M ≤ J-24) (hF : F+4 ≤ 4^75) : 4*(F+4)*4^M ≤ 4^(J-24) := by
  calc 4*(F+4)*4^M ≤ 4*4^75*4^M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hF)
    _ = 4^(1+75+M) := by rw [pow_add,pow_add,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h

theorem ticks_le : Lift21.ticks ≤ 2^1000 := by decide +kernel

theorem coins_paid {F : ℕ} (hF : F ≤ 4^75) : 32*(F:ℝ) ≤ speed*(7/16)^F := by
  have h1 : 2*F+200 ≤ 2^200 := by
    have : (2:ℕ)*4^75+200 ≤ 2^200 := by norm_num
    omega
  refine le_trans ?_ (speed_big h1)
  have : (F:ℝ) ≤ 4^75 := by exact_mod_cast hF
  refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans ?_
  norm_num

theorem attempts {F : ℕ} (hF : F ≤ 4^75) : 200*((2000000:ℕ):ℝ)*Lift21.ticks ≤ speed*edge F := by
  have h1 : 2*F+1040 ≤ 2^200 := by
    have : (2:ℕ)*4^75+1040 ≤ 2^200 := by norm_num
    omega
  have h2 := speed_big h1
  have h3 : (Lift21.ticks:ℝ) ≤ 2^1000 := by exact_mod_cast ticks_le
  have h4 : 400*((2000000:ℕ):ℝ)*Lift21.ticks ≤ 2^1040 := by
    calc 400*((2000000:ℕ):ℝ)*Lift21.ticks ≤ 2^40*2^1000 := mul_le_mul (by norm_num) h3 (Nat.cast_nonneg _) (by positivity)
      _ = 2^1040 := by rw [←pow_add]
  unfold edge
  rw [← mul_div_assoc, le_div_iff₀ (show (0:ℝ) < 2 by norm_num)]
  refine le_trans ?_ (h4.trans h2)
  exact le_of_eq (by ring)

/-- Coins of a climbing round and of the finish, rounds, and the depth of the finish. All that is used of them. -/
theorem numbers : ∃ J M F C : ℕ, 25 ≤ J ∧ J ≤ 2^51 ∧ 4*f₂ ≤ M ∧ 4*J*f₂+50*f₁ ≤ F ∧ 4*(F+4)*4^M = C ∧ C ≤ 4^(J-24) ∧ M ≤ 4^75 ∧ F ≤ 4^75 := by
  have h2 : f₂ ≤ 2^47 := by norm_num [f₂]
  have h1 : f₁ ≤ 2^133 := by norm_num [f₁]
  obtain ⟨J,hJ⟩ : ∃ J : ℕ, J = 2^50 := ⟨_,rfl⟩
  obtain ⟨M,hM⟩ : ∃ M : ℕ, M = 2^49 := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F : ℕ, F = 2^140 := ⟨_,rfl⟩
  norm_num at hJ hM hF h1 h2
  have e1 : (4:ℕ)^75 = 1427247692705959881058285969449495136382746624 := by norm_num
  have b1 : F+4 ≤ 4^75 := by omega
  refine ⟨J,M,F,_,by omega,by omega,by omega,?_,rfl,many_rounds (by omega) b1,by omega,by omega⟩
  subst hJ
  omega

variable {g : Goal}

theorem deepTop (p : Spot g) {J : ℕ} (hJ : J ≤ 2^51) : J ≤ p.top := by
  have one := g.property
  have r := (rate_bounds g.val (installed g).plan one).2.1
  have enough : Lift21.speed * SelfOrg.rate g.val (installed g).plan ≤ ((installed g).plan.a:ℝ)^2 := Assembly.receiver.enough g
  -- the base of the layout
  obtain ⟨N,hN⟩ : ∃ N : ℕ, N = 2^52 := ⟨_,rfl⟩
  norm_num at hN
  have sp : (2:ℝ)^(N*2) ≤ Lift21.speed := Lift21.Many.spare_big (by norm_num; omega)
  have a2 : ((2^N:ℕ):ℝ)^2 ≤ ((installed g).plan.a:ℝ)^2 := by
    rw [Nat.cast_pow,←pow_mul,Nat.cast_ofNat]
    exact (sp.trans (le_mul_of_one_le_right ((by positivity : (0:ℝ) ≤ 2^(N*2)).trans sp) r)).trans enough
  have a3 : 2^N ≤ (installed g).plan.a := by exact_mod_cast le_of_sq_le_sq a2 (Nat.cast_nonneg _)
  have a4 : 2^N ≤ ((installed g).lev p.n).Q := by
    change 2^N ≤ (installed g).plan.R^(p.n+2)
    exact (a3.trans (installed g).plan.bounded).trans (Nat.le_self_pow (by omega) _)
  by_contra! less
  have b1 : 5*((installed g).lev p.n).Q < 4^p.top := sizeRank_le.mp le_rfl
  have b2 : 4^p.top ≤ 2^N := by
    rw [show (4:ℕ) = 2^2 by norm_num,←pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    norm_num at hJ; omega
  omega

end Spot
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.numbers
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.deepTop
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Spot.attempts
