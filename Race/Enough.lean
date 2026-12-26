module

public import Race.Climb

/-! The layout, chosen before the noise and the history, leaves room for enough blocks. Here `s` is the
free part of the speed and W the number of full attempts one block may take. -/

@[expose] public section

namespace Gacs.Paper.Lift21.Many
open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section
variable (f : Layout) (n : ℕ) (c : ℝ)

theorem enough_blocks {s : ℝ} (hc : 1 < c) (h : s*rate c f ≤ (f.a:ℝ)^2) {W F : ℕ} (W0 : 0 < W)
    (big : 200*W*ticks ≤ s*edge F) :
    -Real.log (portion f n c) ≤ ((rounds f n/W : ℕ):ℝ)*(edge F/2) := by
  have r := (rate_bounds c f hc).2.1
  have e0 : 0 < edge F := by unfold edge; positivity
  have e1 : edge F ≤ 1/2 := by
    unfold edge; have : (7/16:ℝ)^F ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
  have t0 : (0:ℝ) < ticks := by exact_mod_cast (by decide : 0 < ticks)
  have w0 : (0:ℝ) < W := by exact_mod_cast W0
  set N := rounds f n/W
  set k : ℝ := (↑(n+1:ℕ):ℝ)^2
  have k1 : 1 ≤ k := one_le_pow₀ (by norm_cast; omega)
  have a1 : (f.a:ℝ)^(n+2) < (rounds f n:ℝ)*ticks+ticks := by
    exact_mod_cast Nat.lt_div_mul_add (a := f.a^(n+2)) (by decide : 0 < ticks)
  have a2 : (rounds f n:ℝ) < N*W+W := by exact_mod_cast Nat.lt_div_mul_add (a := rounds f n) W0
  have a3 : s*rate c f*k ≤ (f.a:ℝ)^(n+2) := by
    have w : k ≤ (f.a:ℝ)^n := by unfold k; exact_mod_cast quadratic f n
    rw [pow_add,mul_comm ((f.a:ℝ)^n)]
    exact mul_le_mul h w (by positivity) (sq_nonneg _)
  have w1 : (1:ℝ) ≤ W := by exact_mod_cast W0
  -- N*W*ticks is at least s*rate*k - 2*W*ticks
  have a4 : s*rate c f*k ≤ (N+2)*(W*ticks) := by
    have := mul_le_mul_of_nonneg_right a2.le t0.le
    nlinarith [mul_le_mul_of_nonneg_right w1 t0.le]
  have wt : (0:ℝ) < W*ticks := by positivity
  have rk : 0 ≤ rate c f*k := by positivity
  have a5 : 200*(rate c f*k) ≤ (N+2)*edge F := by
    apply le_of_mul_le_mul_right _ wt
    calc 200*(rate c f*k)*(W*ticks) = (200*W*ticks)*(rate c f*k) := by ring
      _ ≤ (s*edge F)*(rate c f*k) := mul_le_mul_of_nonneg_right big rk
      _ = (s*rate c f*k)*edge F := by ring
      _ ≤ ((N+2)*(W*ticks))*edge F := mul_le_mul_of_nonneg_right a4 e0.le
      _ = _ := by ring
  have log : -Real.log (portion f n c) = (rate c f+1)*((n:ℝ)+4)^2 := by
    unfold portion Adaptive.theta
    rw [Real.log_exp]; push_cast; ring
  rw [log]
  have q : ((n:ℝ)+4)^2 ≤ 16*k := by unfold k; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have v : (rate c f+1)*((n:ℝ)+4)^2 ≤ 32*(rate c f*k) := by
    calc _ ≤ (2*rate c f)*(16*k) := mul_le_mul (by linarith) q (by positivity) (by linarith)
      _ = _ := by ring
  have : 1 ≤ rate c f*k := one_le_mul_of_one_le_of_one_le r k1
  nlinarith

theorem fair_layout {b : Bottom} {c : ℝ} (m : Trial b c) {s : ℝ} (hc : 1 < c) (s0 : 0 < s)
    (h : s*rate c b.plan ≤ (b.plan.a:ℝ)^2) {M : ℕ} (big : 32*M ≤ s*(7/16)^M) :
    Fair M (1/(b.plan.R:ℝ)^2) ∧ ∀ k, bias b.plan.R m.η k ≤ 1/(b.plan.R:ℝ)^2 := by
  refine ⟨⟨by positivity,?_⟩,fun k => (bias_tiny b.plan.large m.pos (below m) k).2.le⟩
  have r := (rate_bounds c b.plan hc).2.1
  have ar : (b.plan.a:ℝ) ≤ b.plan.R := by exact_mod_cast b.plan.bounded
  have a0 : (0:ℝ) ≤ b.plan.a := Nat.cast_nonneg _
  have R2 : s ≤ (b.plan.R:ℝ)^2 := by nlinarith
  have pos : (0:ℝ) < (b.plan.R:ℝ)^2 := lt_of_lt_of_le s0 R2
  rw [mul_one_div,div_le_iff₀ pos]
  calc (32*M:ℝ) ≤ s*(7/16)^M := big
    _ ≤ (b.plan.R:ℝ)^2*(7/16)^M := mul_le_mul_of_nonneg_right R2 (by positivity)
    _ = _ := mul_comm _ _

/-- What is left of growth: legal plans of requests, in blocks which climb and finish, such that a
clean history without an arrival spoils every block. The constants M, F, C and W do not depend on the
height, the layout or the noise. -/
theorem blocked_of_plan {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)
    {s : ℝ} (hc : 1 < c) (s0 : 0 < s) (h : s*rate c b.plan ≤ (b.plan.a:ℝ)^2) {K C M F W : ℕ}
    (cb : 4*(F+4)*4^M ≤ C) (W0 : 0 < W) (wb : 200*W*ticks ≤ s*edge F)
    (mb : 32*M ≤ s*(7/16)^M) (fb : 32*F ≤ s*(7/16)^F)
    (p : BlockPlan m u n x (climb K C M F) (rounds b.plan n/W))
    (all : ∀ w ∈ pending m u n x, ∀ k, failed m u n x p (climb K C M F).ruin w k) :
    Blocked m u n x := by
  refine ⟨climb K C M F,_,⟨_,fun r => ?_,(fair_layout m hc s0 h mb).2⟩,
    climb_power cb (Real.exp_pos _) (enough_blocks b.plan n c hc h W0 wb),p,all⟩
  induction r using Fin.lastCases with
  | last => simpa only [climb,Fin.lastCases_last] using (fair_layout m hc s0 h fb).1
  | cast r => simpa only [climb,Fin.lastCases_castSucc] using (fair_layout m hc s0 h mb).1

end
end Gacs.Paper.Lift21.Many
#print axioms Gacs.Paper.Lift21.Many.blocked_of_plan
