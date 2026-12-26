module

public import Cont32.Upper
public import Cont32.Tune
public import Cont32.Statement

/-! Theorem 3.2 from memory on every ground. If one rule of the discrete kind keeps its field
on every ground fine enough for it, then the clock automaton of that rule keeps the field
in every slice of every rate matrix near its own. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper Filter Topology
open Gacs.Strong (Word Table Field Runs Rectangles line read)
open Seven (exactly)
open scoped Classical NNReal
noncomputable section

/-- The field of the clock cell that holds the field of the simulated letter. -/
def lifted (m : ℕ) {q d : ℕ} (F : Field (q+1) d) : Field (Machine.bits m q) d where
  nonempty := F.nonempty
  pos i := Fin.castAdd _ (F.pos i)
  ordered _ _ h := F.ordered h

theorem read_lifted (m : ℕ) {q d : ℕ} (F : Field (q+1) d) (w : Word (Machine.bits m q)) :
    read (lifted m F) w = read F (Machine.out m w) := rfl

/-- The error curve in continuous time. -/
def curve (t : ℝ≥0) : ℝ := if (t:ℝ) < 4 then 1 else ((t:ℝ)/4)^(-2:ℝ)

theorem curve_tendsto : Tendsto curve atTop (𝓝 0) := by
  have a : Tendsto (fun t : ℝ≥0 => ((t:ℝ)/4)^(-2:ℝ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 2 by norm_num)).comp
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_div_const (show (0:ℝ) < 4 by norm_num))
    exact this
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop (4:ℝ≥0)] with t h
  rw [curve,ite_eq_right (not_lt.mpr (by exact_mod_cast h))]

theorem sliced_of (memory : ∃ b : SelfOrg.Bottom, ∀ G : Ground, Moved.Gacs.Paper.SelfOrg.Fine G b.plan →
    Moved.Gacs.Paper.SelfOrg.Lasts G b 2) : Continuous.Sliced := by
  intro κ κ0
  obtain ⟨b,last⟩ := memory
  obtain ⟨c0,l0,l1,_⟩ := SelfOrg.limit_bounds 2 b.plan
  let L := SelfOrg.limit 2 b.plan
  let S := 2*SelfOrg.constant 2 b.plan/L
  have S0 : 0 < S := by positivity
  let ε := min (L^2) (κ/S)
  have ε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have ε1 : ε ≤ 1 := (min_le_left _ _).trans (pow_le_one₀ l0.le l1)
  have pay : S*ε ≤ κ := by
    calc S*ε ≤ S*(κ/S) := mul_le_mul_of_nonneg_left (min_le_right _ _) S0.le
      _ = κ := by field_simp
  obtain ⟨A,hA⟩ : ∃ A, A = 80000*(2*b.plan.K+1) := ⟨_,rfl⟩
  obtain ⟨m,big,e,e0,sim⟩ := Machine.simulate b.marked ε0 ε1 (8*A+16000004) (by omega)
  refine ⟨_,1,Machine.rates m b.tr big,lifted m b.color,e,curve,e0,curve_tendsto,fun s =>
    ⟨Machine.init m (b.init s),?_,fun R near => ?_⟩⟩
  · rw [read_lifted,Machine.out_init]; exact b.initial s
  obtain ⟨δ₀,δp,all⟩ := sim R near
  refine ⟨δ₀,δp,fun δ h le μ run x t _ => ?_⟩
  have : IsProbabilityMeasure μ := run.1
  obtain ⟨g,sl,price,time⟩ := all δ h le
  let C := Machine.clock m (8*A+16000004) g sl.big sl.parts
  have fine : Moved.Gacs.Paper.SelfOrg.Fine C.ground b.plan := by
    change 80000*(2*b.plan.K+1)*((8*A+16000004+4)*g) ≤ (80000*(2*b.plan.K+1)+1)*((8*A+16000004-4)*g)
    rw [← hA,← mul_assoc,← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    rw [show 8*A+16000004-4 = 8*A+16000000 by omega]
    nlinarith
  rw [curve]
  split
  · have : (0:ℝ) ≤ κ := κ0.le
    exact measureReal_le_one.trans (by linarith)
  · rename_i t4
    have t4 : 4 ≤ (t:ℝ) := not_lt.mp t4
    have δ0 := h.1
    have up0 : (0:ℝ) < C.up := by exact_mod_cast Cell.up_pos C
    have up1 : (1:ℝ) ≤ C.up := by
      have : 0 < C.up := by exact_mod_cast up0
      exact_mod_cast this
    let n := ⌊(t:ℝ)/δ⌋₊
    have nlow : (t:ℝ)/δ < n+1 := Nat.lt_floor_add_one _
    have far : (t:ℝ)/4 ≤ (n:ℝ)/C.up := by
      rw [le_div_iff₀ up0]
      rw [div_lt_iff₀ δ0] at nlow
      have time : (C.up:ℝ)*δ ≤ 2 := time
      by_contra no
      push Not at no
      have k1 : ((n:ℝ)+1)*δ < ((t:ℝ)/4*C.up+C.up)*δ := mul_lt_mul_of_pos_right (by linarith) δ0
      have k2 : ((t:ℝ)/4*C.up+C.up)*δ = ((t:ℝ)/4+1)*(C.up*δ) := by ring
      have k3 : ((t:ℝ)/4+1)*(C.up*δ) ≤ ((t:ℝ)/4+1)*2 := by gcongr
      linarith
    have n0 : 0 < n := by
      have : 0 < (n:ℝ)/C.up := lt_of_lt_of_le (by linarith) far
      by_contra z
      rw [show n = 0 by omega] at this
      simp at this
    have rect : Rectangles line (discretize R h) (Machine.init m (b.init s)) 0 μ :=
      Gacs.Strong.table_rectangles run fun _ _ => (add_zero _).ge
    have bound := last C.ground fine s ε ε0 (min_le_left _ _) (exactly (discretize R h)) price μ rect x n n0
    refine bound.le.trans (add_le_add ?_ pay)
    exact Real.rpow_le_rpow_of_nonpos (by linarith) far (by norm_num)

#print axioms sliced_of
end
end Cont32
