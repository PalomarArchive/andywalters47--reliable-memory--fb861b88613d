module

public import Cont32.CoinCell

/-! Choosing the numbers of the clock cell. For each rule and each error there is one
clock automaton, and a distance around its rate matrix, such that every slice of every
matrix within that distance simulates the rule with that error. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper Filter Topology
open Gacs.Strong (Word Triple Table line localRow)
open Seven (Paths MarkedRule timeMark exactly)
open scoped Classical ENNReal
noncomputable section
namespace Machine
variable {q : ℕ} {Tr : MarkedRule q}

theorem costs_vanish {M : ℕ} (hM : 0 < M) : Tendsto (fun m => cost1 m M + (cost2 m M + cost3 m M)) atTop (𝓝 0) := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have p : Tendsto (fun m : ℕ => 2^m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have pr : Tendsto (fun m : ℕ => ((2^m:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp p
  have a : Tendsto (fun m => cost1 m M) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    have := pr.atTop_mul_const (show 0 < (1/(M:ℝ))^2/2 by positivity)
    refine this.congr fun m => by ring
  have b : Tendsto (fun m => cost2 m M) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    have := pr.atTop_mul_const (show 0 < (1/(M:ℝ))^2/6 by positivity)
    refine this.congr fun m => by ring
  have c : Tendsto (fun m => cost3 m M) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    have d : Tendsto (fun m : ℕ => ((2^m/(8*M):ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((Nat.tendsto_div_const_atTop (by omega)).comp p)
    have := d.atTop_mul_const (show 0 < (1:ℝ)^2/6 by positivity)
    refine this.congr fun m => by ring
  simpa using a.add (b.add c)

/-- The simulation of p. 73: one clock automaton, one distance, and then every slice. -/
theorem simulate (mark : timeMark Tr) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (M : ℕ) (hM : 16000004 ≤ M) :
    ∃ (m : ℕ) (big : 1 ≤ m) (e : ℝ), 0 < e ∧ ∀ R : Rates (bits m q), nearRates (rates m Tr big) R e →
      ∃ δ₀ > 0, ∀ (δ : ℝ) (h : smallStep R δ), δ ≤ δ₀ → ∃ (g : ℕ) (s : Slice M g δ),
        Cell.Priced (clock m M g s.big s.parts) Tr (exactly (discretize R h)) ε ∧
          ((clock m M g s.big s.parts).up:ℝ)*δ ≤ 2 := by
  have M0 : 0 < M := by omega
  have MR : (16000004:ℝ) ≤ M := by exact_mod_cast hM
  have M0R : (0:ℝ) < M := by linarith
  have lim := (costs_vanish M0).const_mul ((2*M+14:ℕ):ℝ)
  rw [mul_zero] at lim
  obtain ⟨m,small,big⟩ := ((lim.eventually (gt_mem_nhds (show 0 < 2*ε by linarith))).and (eventually_ge_atTop 1)).exists
  have W : (0:ℝ) < Fintype.card (Word (bits m q)) := by exact_mod_cast Fintype.card_pos
  let e := min (ε/8) (1/(2*M)) / Fintype.card (Word (bits m q))
  have e0 : 0 < e := div_pos (lt_min (by linarith) (by positivity)) W
  have se : spread m q e = min (ε/8) (1/(2*M)) := by rw [spread,mul_div_cancel₀ _ W.ne']
  refine ⟨m,big,e,e0,fun R near => ⟨1/(2*M^2),by positivity,fun δ h le => ?_⟩⟩
  have δ0 := h.1
  let g := ⌊1/(M*δ)⌋₊
  have gl : (g:ℝ) ≤ 1/(M*δ) := Nat.floor_le (by positivity)
  have gh : 1/(M*δ) < g+1 := Nat.lt_floor_add_one _
  have Mδ : M*δ ≤ 1/(2*M) := by
    calc M*δ ≤ M*(1/(2*M^2)) := mul_le_mul_of_nonneg_left le M0R.le
      _ = _ := by field_simp
  have half : 1/(2*(M:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have s : Slice M g δ := by
    refine ⟨hM,Nat.floor_pos.mpr ?_,?_,?_⟩
    · rw [le_div_iff₀ (by positivity)]; linarith
    · calc (M:ℝ)*g*δ = g*(M*δ) := by ring
        _ ≤ 1/(M*δ)*(M*δ) := mul_le_mul_of_nonneg_right gl (by positivity)
        _ = 1 := by field_simp
    · have : 1 < (g+1)*(M*δ) := by rwa [div_lt_iff₀ (by positivity)] at gh
      nlinarith
  have nr : Near Tr big R M e := ⟨near,se.trans_le (min_le_right _ _)⟩
  have sp0 := spread_nonneg nr
  have sp1 : spread m q e ≤ ε/8 := se.trans_le (min_le_left _ _)
  have upδ : (((M+4)*g:ℕ):ℝ)*δ ≤ 2 := by
    have := s.short
    push_cast
    have g0 : (0:ℝ) ≤ g*δ := by positivity
    nlinarith
  have up0 : (0:ℝ) ≤ (((M+4)*g:ℕ):ℝ) := Nat.cast_nonneg _
  have up1 : (1:ℝ) ≤ (((M+4)*g:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (show 0 < M+4 by omega) s.parts
  refine ⟨g,s,⟨rfl,fun c => ?_,fun a j x t => ?_⟩,upδ⟩
  · refine Seven.covers_le _ (flags_paid h s nr mark c) (ENNReal.ofReal_le_ofReal ?_)
    have f : ((2*((M+4)*g)+3:ℕ):ℝ)*(δ*spread m q e) ≤ 10*spread m q e := by
      have : ((2*((M+4)*g)+3:ℕ):ℝ) ≤ 5*(((M+4)*g:ℕ):ℝ) := by push_cast at up1 ⊢; linarith
      calc _ ≤ 5*(((M+4)*g:ℕ):ℝ)*(δ*spread m q e) := mul_le_mul_of_nonneg_right this (mul_nonneg δ0.le sp0)
        _ = 5*((((M+4)*g:ℕ):ℝ)*δ)*spread m q e := by ring
        _ ≤ 5*2*spread m q e := by gcongr
        _ = _ := by ring
    rw [total]
    have small : ((2*M+14:ℕ):ℝ)*(cost1 m M + (cost2 m M + cost3 m M)) < 2*ε := small
    linarith
  · refine coin_paid h s near mark ε0.le ε1 sp1 ?_ a j x t
    calc ((2*((M+4)*g):ℕ):ℝ)*(δ*spread m q e) = 2*((((M+4)*g:ℕ):ℝ)*δ)*spread m q e := by push_cast; ring
      _ ≤ 2*2*spread m q e := by gcongr
      _ ≤ ε/2 := by linarith

#print axioms simulate
end Machine
end
end Cont32
