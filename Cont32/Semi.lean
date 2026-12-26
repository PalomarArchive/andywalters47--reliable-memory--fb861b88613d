module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! Short steps multiply up to the exponential: if D(δ) = 1 + δG + o(δ), then
D(δ)^m tends to exp(rG) when δ → 0 and mδ → r. -/

@[expose] public section

namespace Gacs.Paper.Continuous
open Filter Topology
noncomputable section

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]

theorem pow_close {a b : 𝔸} {K e : ℝ} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) (K1 : 1 ≤ K)
    (h : ‖a-b‖ ≤ e) (m : ℕ) : ‖a^m-b^m‖ ≤ m*K^m*e := by
  have K0 : 0 ≤ K := zero_le_one.trans K1
  have e0 : 0 ≤ e := (norm_nonneg _).trans h
  induction m with
  | zero => simp
  | succ m ih =>
    have p : ‖a^m‖ ≤ K^m := (norm_pow_le a m).trans (pow_le_pow_left₀ (norm_nonneg _) ha m)
    have s : a^(m+1)-b^(m+1) = a^m*(a-b) + (a^m-b^m)*b := by noncomm_ring
    have x : ‖a^m*(a-b)‖ ≤ K^m*e :=
      (norm_mul_le _ _).trans (mul_le_mul p h (norm_nonneg _) (by positivity))
    have y : ‖(a^m-b^m)*b‖ ≤ (m*K^m*e)*K :=
      (norm_mul_le _ _).trans (mul_le_mul ih hb (norm_nonneg _) (by positivity))
    have z : K^m*e ≤ K^(m+1)*e :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ K1 (Nat.le_succ m)) e0
    rw [s]
    refine (norm_add_le _ _).trans ((add_le_add (x.trans z) y).trans (le_of_eq ?_))
    push_cast; ring

variable [NormedAlgebra ℝ 𝔸]

theorem short_norm {D : ℝ → 𝔸} {G : 𝔸} (d : HasDerivAt D G 0) (one : D 0 = 1) :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 < δ → ‖D δ‖ ≤ Real.exp (δ*(‖G‖+1)) := by
  have o := (hasDerivAt_iff_isLittleO_nhds_zero.mp d).def one_pos
  filter_upwards [o] with δ h pos
  simp only [zero_add,one,one_mul,Real.norm_of_nonneg pos.le] at h
  have e : D δ = (D δ - 1 - δ•G) + (1 + δ•G) := by abel
  have g : ‖(1:𝔸) + δ•G‖ ≤ 1 + δ*‖G‖ := (norm_add_le _ _).trans (by
    rw [norm_one,norm_smul,Real.norm_of_nonneg pos.le])
  have t : ‖D δ‖ ≤ δ + (1 + δ*‖G‖) := by
    rw [e]; exact (norm_add_le _ _).trans (add_le_add h g)
  refine t.trans (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
  ring

theorem powers [CompleteSpace 𝔸] {D : ℝ → 𝔸} {G : 𝔸} (d : HasDerivAt D G 0) (one : D 0 = 1)
    {δ : ℕ → ℝ} (pos : ∀ k, 0 < δ k) (z : Tendsto δ atTop (𝓝 0)) {m : ℕ → ℕ} {r : ℝ}
    (l : Tendsto (fun k => m k * δ k) atTop (𝓝 r)) :
    Tendsto (fun k => D (δ k)^(m k)) atTop (𝓝 (NormedSpace.exp (r•G))) := by
  let E : ℝ → 𝔸 := fun s => NormedSpace.exp (s•G)
  have dE : HasDerivAt E G 0 := by
    simpa [E] using hasDerivAt_exp_smul_const (𝕂 := ℝ) G (0:ℝ)
  have oneE : E 0 = 1 := by simp [E]
  have cE : Continuous E := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    exact (hasDerivAt_exp_smul_const (𝕂 := ℝ) G s).continuousAt
  have pw (k : ℕ) : E (δ k)^(m k) = E (m k * δ k) := by
    let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    simp only [E]
    rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have limE : Tendsto (fun k => E (δ k)^(m k)) atTop (𝓝 (E r)) := by
    simp only [pw]
    exact (cE.tendsto r).comp l
  have gap : Tendsto (fun k => D (δ k)^(m k) - E (δ k)^(m k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    have dd : HasDerivAt (fun s => D s - E s) 0 0 := by
      have := HasDerivAt.fun_sub d dE
      rw [sub_self] at this
      exact this
    have near := z.eventually ((short_norm d one).and (short_norm dE oneE))
    have r0 : ∀ᶠ k in atTop, (m k : ℝ)*δ k < r+1 := l.eventually_lt_const (by linarith)
    have rn : 0 ≤ r := ge_of_tendsto' l fun k => mul_nonneg (Nat.cast_nonneg _) (pos k).le
    intro η ηp
    let c := ‖G‖+1
    have cp : 0 ≤ c := by positivity
    let B := (r+1)*Real.exp ((r+1)*c)
    have Bp : 0 < B := by positivity
    have o := z.eventually ((hasDerivAt_iff_isLittleO_nhds_zero.mp dd).def (half_pos (div_pos ηp Bp)))
    have all := near.and (r0.and o)
    obtain ⟨K,hK⟩ := eventually_atTop.mp all
    refine ⟨K,fun k hk => ?_⟩
    obtain ⟨⟨a,b⟩,s,q⟩ := hK k hk.le
    simp only [zero_add,one,oneE,sub_self,sub_zero,smul_zero,Real.norm_of_nonneg (pos k).le] at q
    have big : 1 ≤ Real.exp (δ k*c) := Real.one_le_exp (mul_nonneg (pos k).le cp)
    have u := pow_close (a (pos k)) (b (pos k)) big q (m k)
    rw [dist_zero_right]
    have ex : Real.exp (δ k*c)^(m k) ≤ Real.exp ((r+1)*c) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have mk0 : 0 ≤ (m k:ℝ)*δ k := mul_nonneg (Nat.cast_nonneg _) (pos k).le
    calc _ ≤ (m k:ℝ)*Real.exp (δ k*c)^(m k)*(η/B/2*δ k) := u
      _ = ((m k:ℝ)*δ k)*Real.exp (δ k*c)^(m k)*(η/B/2) := by ring
      _ ≤ (r+1)*Real.exp ((r+1)*c)*(η/B/2) := by gcongr
      _ = η/2 := by change B*(η/B/2) = _; field_simp
      _ < η := half_lt_self ηp
  simpa using gap.add limE

end
end Gacs.Paper.Continuous
#print axioms Gacs.Paper.Continuous.powers
