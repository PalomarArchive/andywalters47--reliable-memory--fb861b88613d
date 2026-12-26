module

public import Strong32.Leaves
public import Cont32.Tune

/-! Theorem 3.2 with one fixed rate matrix, step 10. The choice of the clock automaton. The number of hand
positions is chosen from the design only. After that the matrix is fixed, and every slice of every matrix
within any e' ≤ e of it has the prices which the proof needs. The proof follows `Cont32.Machine.simulate`. -/

@[expose] public section

namespace Strong32
open MeasureTheory Gacs.Paper Filter Topology Cont32 Cont32.Machine
open Gacs.Strong (Word Triple Table line localRow)
open Seven (Paths MarkedRule timeMark exactly)
open scoped Classical ENNReal
noncomputable section
variable {q : ℕ} {Tr : MarkedRule q}

/-- As `simulate`, for ONE matrix and every smaller perturbation ε', and with the price X of a dirty tile. -/
theorem tuned (mark : timeMark Tr) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (M : ℕ) (hM : 16000004 ≤ M) {X : ℝ} (X0 : 0 < X) :
    ∃ (m : ℕ) (big : 1 ≤ m) (e : ℝ), 0 < e ∧ ∀ e', e' ≤ e → ∀ R : Rates (bits m q), nearRates (rates m Tr big) R e' →
      ∃ δ₀ > 0, ∀ (δ : ℝ) (h : smallStep R δ), δ ≤ δ₀ → ∃ (g : ℕ) (s : Slice M g δ),
        Cell.Priced (clock m M g s.big s.parts) Tr (exactly (discretize R h)) ε ∧
          ((clock m M g s.big s.parts).up:ℝ)*δ ≤ 2 ∧ Near Tr big R M e' ∧ leaf m M g (δ*spread m q e') ≤ X := by
  have M0 : 0 < M := by omega
  have MR : (16000004:ℝ) ≤ M := by exact_mod_cast hM
  have M0R : (0:ℝ) < M := by linarith
  have lim := (costs_vanish M0).const_mul ((2*M+14:ℕ):ℝ)
  rw [mul_zero] at lim
  obtain ⟨m,small,big⟩ := ((lim.eventually (gt_mem_nhds (show 0 < min (2*ε) (X/2) from lt_min (by linarith) (by linarith)))).and (eventually_ge_atTop 1)).exists
  have W : (0:ℝ) < Fintype.card (Word (bits m q)) := by exact_mod_cast Fintype.card_pos
  let e := min (min (ε/8) (X/8)) (1/(2*M)) / Fintype.card (Word (bits m q))
  have e0 : 0 < e := div_pos (lt_min (lt_min (by linarith) (by linarith)) (by positivity)) W
  have se : spread m q e = min (min (ε/8) (X/8)) (1/(2*M)) := by rw [spread,mul_div_cancel₀ _ W.ne']
  refine ⟨m,big,e,e0,fun e' le' R near' => ⟨1/(2*M^2),by positivity,fun δ h le => ?_⟩⟩
  have near : nearRates (rates m Tr big) R e := fun r s => (near' r s).trans_le le'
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
  have sp1 : spread m q e ≤ ε/8 := (se.trans_le (min_le_left _ _)).trans (min_le_left _ _)
  have upδ : (((M+4)*g:ℕ):ℝ)*δ ≤ 2 := by
    have := s.short
    push_cast
    have g0 : (0:ℝ) ≤ g*δ := by positivity
    nlinarith
  have up0 : (0:ℝ) ≤ (((M+4)*g:ℕ):ℝ) := Nat.cast_nonneg _
  have up1 : (1:ℝ) ≤ (((M+4)*g:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (show 0 < M+4 by omega) s.parts
  have nr' : Near Tr big R M e' := ⟨near',(mul_le_mul_of_nonneg_left le' W.le).trans nr.small⟩
  have sp' : spread m q e' ≤ X/8 :=
    (mul_le_mul_of_nonneg_left le' W.le).trans ((se.trans_le (min_le_left _ _)).trans (min_le_right _ _))
  have sum0 : 0 ≤ cost1 m M + (cost2 m M + cost3 m M) := by unfold cost1 cost2 cost3; positivity
  refine ⟨g,s,⟨rfl,fun c => ?_,fun a j x t => ?_⟩,upδ,nr',?_⟩
  rotate_left 2
  · have f : ((rows M g:ℕ):ℝ)*(δ*spread m q e') ≤ X/4 := by
      have p0 := spread_nonneg nr'
      calc _ = ((((M+4)*g:ℕ):ℝ)*δ)*spread m q e' := by unfold rows; ring
        _ ≤ 2*(X/8) := mul_le_mul upδ sp' p0 (by norm_num)
        _ = _ := by ring
    have a : ((2*M+14:ℕ):ℝ)*(cost1 m M + (cost2 m M + cost3 m M)) < X/2 := (lt_min_iff.mp small).2
    have b : ((M+4:ℕ):ℝ)*(cost1 m M + (cost2 m M + cost3 m M)) ≤ ((2*M+14:ℕ):ℝ)*(cost1 m M + (cost2 m M + cost3 m M)) :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) sum0
    rw [leaf]
    linarith
  · refine Seven.covers_le _ (flags_paid h s nr mark c) (ENNReal.ofReal_le_ofReal ?_)
    have f : ((2*((M+4)*g)+3:ℕ):ℝ)*(δ*spread m q e) ≤ 10*spread m q e := by
      have : ((2*((M+4)*g)+3:ℕ):ℝ) ≤ 5*(((M+4)*g:ℕ):ℝ) := by push_cast at up1 ⊢; linarith
      calc _ ≤ 5*(((M+4)*g:ℕ):ℝ)*(δ*spread m q e) := mul_le_mul_of_nonneg_right this (mul_nonneg δ0.le sp0)
        _ = 5*((((M+4)*g:ℕ):ℝ)*δ)*spread m q e := by ring
        _ ≤ 5*2*spread m q e := by gcongr
        _ = _ := by ring
    rw [total]
    have small : ((2*M+14:ℕ):ℝ)*(cost1 m M + (cost2 m M + cost3 m M)) < 2*ε := (lt_min_iff.mp small).1
    linarith
  · refine coin_paid h s near mark ε0.le ε1 sp1 ?_ a j x t
    calc ((2*((M+4)*g):ℕ):ℝ)*(δ*spread m q e) = 2*((((M+4)*g:ℕ):ℝ)*δ)*spread m q e := by push_cast; ring
      _ ≤ 2*2*spread m q e := by gcongr
      _ ≤ ε/2 := by linarith


end
end Strong32
#print axioms Strong32.tuned
