module

public import Strong32.Chance

/-! Theorem 3.2 with a power of the time, step 1. A tree of rank j costs X^(2^j), and with all the trees of its rank
at most (1/2)^(2^j). `Strong32.bad_cost` replaces this by (1/2)^j. Here the double exponential is kept. Nothing else is new. -/

@[expose] public section

namespace Strong32
open MeasureTheory Cont32 Cont32.Machine Gacs.Paper
open Gacs.Strong (Word Triple Field read line localRow)
open Seven (Paths MarkedRule timeMark covers Region exactly)
open Seven.Wide (Obeys)
open scoped Classical ENNReal
noncomputable section

theorem rank_term_sharp {b : ℕ → ℕ} {H : ℕ} (hH : ∀ j, (room b j)^4*many (scale b) j ≤ H^(21*2^j)) {X : ℝ≥0∞}
    (small : (H:ℝ≥0∞)^21*X ≤ 2⁻¹) (j : ℕ) : ((room b j)^4*many (scale b) j:ℕ)*X^(2^j) ≤ (2⁻¹:ℝ≥0∞)^(2^j) := by
  calc _ ≤ ((H^(21*2^j):ℕ):ℝ≥0∞)*X^(2^j) := mul_le_mul_left (by exact_mod_cast hH j) _
    _ = ((H:ℝ≥0∞)^21*X)^(2^j) := by push_cast; rw [mul_pow,← pow_mul]
    _ ≤ _ := pow_le_pow_left₀ zero_le small _

theorem double_sum (J : ℕ) : ∑' j : ℕ, (2⁻¹:ℝ≥0∞)^(2^(J+j)) ≤ 2*2⁻¹^(2^J) := by
  refine (ENNReal.tsum_le_tsum fun j => ?_).trans (half_sum (2^J)).le
  refine pow_le_pow_of_le_one zero_le (by simp) ?_
  have a := two_pow_ge j
  have b : 1 ≤ 2^J := Nat.one_le_two_pow
  rw [pow_add]
  nlinarith

section
variable {m q d M g : ℕ} {Tr : MarkedRule q} {F : Field (q+1) d} {s : Word d} {P : Seven.Wide.Noise (bits m q)} {X I : ℝ≥0∞}

/-- **The probability of a wrong letter**, off the event that the box is not under control. -/
theorem bad_cost_sharp (pass : Passes Tr F) (hM : 16000004 ≤ M) (hg : 0 < g) {a : Word (q+1)} (ha : read F a = s)
    (leafs : ∀ p : Tile, covers P (hold M g p) {w | p ∈ Dirty Tr M g w} X)
    (moves_ : ∀ (y : ℤ) (n : ℕ), covers P {z | z = (y,(n:Time)+1)} {w | ¬legal m Tr w y n} I)
    {μ : Measure (Paths (bits m q))} [IsProbabilityMeasure μ] (r : Obeys line P μ)
    {b : ℕ → ℕ} (b0 : 100 ≤ b 0) {H : ℕ} (H1 : 1 ≤ H) (hH : ∀ j, (room b j)^4*many (scale b) j ≤ H^(21*2^j)) (small : (H:ℝ≥0∞)^21*X ≤ 2⁻¹)
    {N L J : ℕ} {x : ℤ} (hJ : (scale b).rho J+1 ≤ L) (deep : L+20 ≤ N/rows M g) :
    μ {w | bad F s w N x ∧ (∀ y, w 0 y = Machine.init m a) ∧
      ∀ y i, near (L+5) (tileOf M g x N) (tileOf M g y (i*g)) → bad F s w (i*g) y →
        ∀ z, near 50 (tileOf M g y (i*g)) z → Explained (scale b) clash (Dirty Tr M g w) z} ≤
      2*2⁻¹^(2^J) + (rows M g:ℕ)*I*(2*(H:ℝ≥0∞)^21) := by
  have X1 : X ≤ 1 := by
    have h1 : (1:ℝ≥0∞) ≤ (H:ℝ≥0∞)^21 := one_le_pow₀ (by exact_mod_cast H1)
    calc X = 1*X := (one_mul X).symm
      _ ≤ (H:ℝ≥0∞)^21*X := mul_le_mul_left h1 _
      _ ≤ 2⁻¹ := small
      _ ≤ 1 := by simp
  let S := scale b
  let Z := tileOf M g x N
  let U (j : ℕ) : Set (Paths (bits m q)) := {w | ∃ p A, Tree S clash (Dirty Tr M g w) j p A ∧ near (S.rho j+S.r j) Z p}
  let V (j : ℕ) : Set (Paths (bits m q)) := {w | ∃ p A y n, Tree S clash (Dirty Tr M g w) j p A ∧ near (S.rho j+S.r j) Z p ∧
    ¬legal m Tr w y n ∧ near (S.rho (j+1)+1) Z (tileOf M g y n)}
  have c1 (j) : (2*(S.rho j+S.r j)+1)^2 ≤ (room b j)^2 := by
    refine Nat.pow_le_pow_left ?_ 2
    change 2*((scale b).rho j+b j)+1 ≤ 2*((scale b).rho (j+1)+(scale b).rho j+3*b j+20)+1
    omega
  have c2 (j) : (2*(S.rho (j+1)+1)+1)^2 ≤ (room b j)^2 := by
    refine Nat.pow_le_pow_left ?_ 2
    change 2*((scale b).rho (j+1)+1)+1 ≤ 2*((scale b).rho (j+1)+(scale b).rho j+3*b j+20)+1
    omega
  have R1 (j) : 1 ≤ (room b j)^2 := Nat.one_le_pow _ _ (by unfold room; omega)
  have hU (j) : μ (U j) ≤ 2⁻¹^(2^j) := by
    refine (rank_cost leafs r S j _ Z).trans (le_trans ?_ (rank_term_sharp hH small j))
    rw [← mul_assoc,← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.mpr (Nat.mul_le_mul_right _ ((c1 j).trans ?_))) _
    exact Nat.pow_le_pow_right (by unfold room; omega) (by norm_num)
  have hV (j) : μ (V j) ≤ (rows M g:ℕ)*I*((H:ℝ≥0∞)^21*2⁻¹^j) := by
    refine (fault_all hg leafs moves_ r S X1 j _ _ Z).trans (le_trans ?_ (mul_le_mul_right (fault_term hH small j) _))
    calc _ = (rows M g:ℕ)*I*(((2*(S.rho j+S.r j)+1)^2*(2*(S.rho (j+1)+1)+1)^2*many S j:ℕ)*X^(2^j-1)) := by push_cast; ring
      _ ≤ _ := by
        refine mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr (Nat.mul_le_mul_right _ ?_)) _) _
        exact (Nat.mul_le_mul (c1 j) (c2 j)).trans (le_of_eq (by ring))
  refine (measure_mono (t := (⋃ j, U (J+j)) ∪ ⋃ j, V j) ?_).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · rintro w ⟨h,st,cov⟩
    rcases paid pass hM hg ha st S b0 rfl hJ deep cov h with ⟨j,p,A,hj,t,n⟩|⟨j,p,A,y,n,t,e⟩
    · refine .inl (Set.mem_iUnion.mpr ⟨j-J,?_⟩)
      rw [Nat.add_sub_cancel' hj]
      exact ⟨p,A,t,n⟩
    · exact .inr (Set.mem_iUnion.mpr ⟨j,p,A,y,n,t,e⟩)
  · refine (measure_iUnion_le _).trans ((tsum_le_tsum fun j => hU (J+j)).trans (double_sum J))
  · refine (measure_iUnion_le _).trans ((tsum_le_tsum hV).trans ?_)
    have e := half_sum 0
    simp only [zero_add,pow_zero,mul_one] at e
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,e,mul_comm ((H:ℝ≥0∞)^21)]
end

end
end Strong32
#print axioms Strong32.bad_cost_sharp
