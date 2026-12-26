module

public import Strong32.Trace

/-! Theorem 3.2 with one fixed rate matrix, step 9. The price of the trace. The dirty tiles of a tree have
disjoint places, so a tree of rank j costs X^(2^j). An illegal move has one place, which lies in at most one
of these tiles, so it costs its own rate times X^(2^j-1). The sum over all trees converges, and only the
illegal move carries the size of the perturbation. -/

@[expose] public section

namespace Strong32
open MeasureTheory Cont32 Cont32.Machine Gacs.Paper
open Gacs.Strong (Word Triple Field read line localRow)
open Seven (Paths MarkedRule timeMark covers Region exactly)
open Seven.Wide (Obeys)
open scoped Classical ENNReal
noncomputable section

/-- A paid event has at most the probability which was paid. -/
theorem chance {q : ℕ} {P : Seven.Wide.Noise q} {μ : Measure (Paths q)} [IsProbabilityMeasure μ] (r : Obeys line P μ)
    {V : Region} {D : Set (Paths q)} {b : ℝ≥0∞} (h : covers P V D b) : μ D ≤ b := by
  obtain ⟨F,B,N,pay⟩ := h
  let E := {w | ∀ n ≥ N, 1 ≤ F n w}
  have mE : MeasurableSet E := by
    simp only [E,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_le measurable_const (B.meas i)
  have c : covers P V E b := ⟨F,B,N,fun n l w hw => hw n l⟩
  have k := Seven.conditional r c mE (u := 0) (fun _ _ => zero_le) (H := Set.univ) (Or.inl rfl)
  rw [Set.univ_inter,measure_univ,one_mul] at k
  refine le_trans (measure_mono ?_) k
  exact fun w hw n l => pay n l w hw

theorem union_card {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (I : Finset ι) {f : ι → Set Ω} {c : ℝ≥0∞} {k : ℕ}
    (hk : I.card ≤ k) (h : ∀ i ∈ I, μ (f i) ≤ c) : μ {w | ∃ i ∈ I, w ∈ f i} ≤ k*c := by
  have e : {w | ∃ i ∈ I, w ∈ f i} = ⋃ i ∈ I, f i := by ext w; simp
  rw [e]
  refine (measure_biUnion_finset_le I f).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast hk) _

section
variable {m q M g : ℕ} {Tr : MarkedRule q} {P : Seven.Wide.Noise (bits m q)} {X I : ℝ≥0∞} (hg : 0 < g)
  (leafs : ∀ p : Tile, covers P (hold M g p) {w | p ∈ Dirty Tr M g w} X)
  (moves_ : ∀ (y : ℤ) (n : ℕ), covers P {z | z = (y,(n:Time)+1)} {w | ¬legal m Tr w y n} I)
  {μ : Measure (Paths (bits m q))} [IsProbabilityMeasure μ] (r : Obeys line P μ) (S : Scale)
include r leafs

theorem tree_cost (j : ℕ) (p : Tile) (A : Finset Tile) :
    μ {w | Tree S clash (Dirty Tr M g w) j p A} ≤ X^(2^j) := by
  by_cases some : ∃ w : Paths (bits m q), Tree S clash (Dirty Tr M g w) j p A
  swap
  · rw [show {w | Tree S clash (Dirty Tr M g w) j p A} = ∅ from Set.eq_empty_of_forall_notMem fun w h => some ⟨w,h⟩]
    simp
  obtain ⟨w₀,t₀⟩ := some
  have c := Seven.product (s := A) (fun a _ => leafs a)
    (fun a ha b hb ne => hold_apart M g (t₀.apart clash_symm a ha b hb ne))
  rw [Finset.prod_const,t₀.card clash_self] at c
  refine le_trans (measure_mono ?_) (chance r c)
  exact fun w (hw : Tree S clash (Dirty Tr M g w) j p A) a ha => hw.dirty a ha

include moves_ in
theorem fault_cost (X1 : X ≤ 1) (j : ℕ) (p : Tile) (A : Finset Tile) (y : ℤ) (n : ℕ) :
    μ {w | Tree S clash (Dirty Tr M g w) j p A ∧ ¬legal m Tr w y n} ≤ I*X^(2^j-1) := by
  by_cases some : ∃ w : Paths (bits m q), Tree S clash (Dirty Tr M g w) j p A
  swap
  · rw [show {w | Tree S clash (Dirty Tr M g w) j p A ∧ ¬legal m Tr w y n} = ∅ from
      Set.eq_empty_of_forall_notMem fun w h => some ⟨w,h.1⟩]
    simp
  obtain ⟨w₀,t₀⟩ := some
  have sep := fun a ha b hb ne => hold_apart M g (t₀.apart clash_symm a ha b hb ne)
  obtain ⟨a₀,ha₀,out_⟩ : ∃ a₀ ∈ A, ∀ a ∈ A.erase a₀, (y,(n:Time)+1) ∉ hold M g a := by
    by_cases e : ∃ a ∈ A, (y,(n:Time)+1) ∈ hold M g a
    · obtain ⟨a,ha,z⟩ := e
      refine ⟨a,ha,fun b hb z' => ?_⟩
      obtain ⟨ne,hb⟩ := Finset.mem_erase.mp hb
      exact Set.disjoint_left.mp (sep b hb a ha ne) z' z
    · push Not at e
      exact ⟨p,t₀.root,fun a ha => e a (Finset.mem_of_mem_erase ha)⟩
  have c := Seven.product (s := A.erase a₀) (fun a _ => leafs a)
    (fun a ha b hb ne => sep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) ne)
  rw [Finset.prod_const,Finset.card_erase_of_mem ha₀,t₀.card clash_self] at c
  have d := Seven.both (moves_ y n) c (Set.disjoint_left.mpr (by
    rintro z rfl ⟨a,ha,z'⟩
    exact out_ a ha z'))
  refine le_trans (measure_mono ?_) (chance r d)
  exact fun w (hw : Tree S clash (Dirty Tr M g w) j p A ∧ ¬legal m Tr w y n) =>
    ⟨hw.2,fun a ha => hw.1.dirty a (Finset.mem_of_mem_erase ha)⟩

theorem rank_cost (j d : ℕ) (Z : Tile) :
    μ {w | ∃ p A, Tree S clash (Dirty Tr M g w) j p A ∧ near d Z p} ≤ ((2*d+1)^2:ℕ)*((many S j:ℕ)*X^(2^j)) := by
  refine le_trans (measure_mono ?_) (union_card μ (box d Z) (card_box d Z).le (c := (many S j:ℕ)*X^(2^j))
    (f := fun p => {w | ∃ A ∈ grown S j p, w ∈ {w | Tree S clash (Dirty Tr M g w) j p A}}) fun p _ => ?_)
  · rintro w ⟨p,A,t,n⟩
    exact ⟨p,mem_box.mpr n,A,t.counted,t⟩
  · exact union_card μ _ (grown_card j p) fun A _ => tree_cost leafs r S j p A

include moves_ hg in
theorem fault_all (X1 : X ≤ 1) (j d e : ℕ) (Z : Tile) :
    μ {w | ∃ p A y n, Tree S clash (Dirty Tr M g w) j p A ∧ near d Z p ∧ ¬legal m Tr w y n ∧ near e Z (tileOf M g y n)} ≤
      ((2*d+1)^2:ℕ)*((many S j:ℕ)*(((2*e+1)^2:ℕ)*((rows M g:ℕ)*(I*X^(2^j-1))))) := by
  have r0 : 0 < rows M g := Nat.mul_pos (by omega) hg
  refine le_trans (measure_mono ?_) (union_card μ (box d Z) (card_box d Z).le
    (f := fun p => {w | ∃ A ∈ grown S j p, w ∈ {w | ∃ u ∈ box e Z, w ∈ {w | ∃ n ∈ Finset.Ico (u.2.toNat*rows M g) ((u.2.toNat+1)*rows M g),
      w ∈ {w | Tree S clash (Dirty Tr M g w) j p A ∧ ¬legal m Tr w u.1 n}}}}) fun p _ => ?_)
  · rintro w ⟨p,A,y,n,t,a,l,b⟩
    refine ⟨p,mem_box.mpr a,A,t.counted,_,mem_box.mpr b,n,?_,t,l⟩
    change n ∈ Finset.Ico (((n/rows M g:ℕ):ℤ).toNat*rows M g) ((((n/rows M g:ℕ):ℤ).toNat+1)*rows M g)
    rw [Int.toNat_natCast]
    exact Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) r0⟩
  · refine union_card μ _ (grown_card j p) fun A _ => union_card μ _ (card_box e Z).le fun u _ => union_card μ _ ?_ fun n _ => ?_
    · rw [Nat.card_Ico,add_mul]; omega
    · exact fault_cost leafs moves_ r S X1 j p A u.1 n

end

theorem two_pow_ge (j : ℕ) : j+1 ≤ 2^j := Nat.lt_two_pow_self

theorem half_sum (J : ℕ) : ∑' j : ℕ, (2⁻¹:ℝ≥0∞)^(J+j) = 2*2⁻¹^J := by
  simp only [pow_add]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv,mul_comm]

section
variable {b : ℕ → ℕ} {H : ℕ} (hH : ∀ j, (room b j)^4*many (scale b) j ≤ H^(21*2^j)) {X : ℝ≥0∞} (small : (H:ℝ≥0∞)^21*X ≤ 2⁻¹)
include hH small

theorem rank_term (j : ℕ) : ((room b j)^4*many (scale b) j:ℕ)*X^(2^j) ≤ (2⁻¹:ℝ≥0∞)^j := by
  calc _ ≤ ((H^(21*2^j):ℕ):ℝ≥0∞)*X^(2^j) := mul_le_mul_left (by exact_mod_cast hH j) _
    _ = ((H:ℝ≥0∞)^21*X)^(2^j) := by push_cast; rw [mul_pow,← pow_mul]
    _ ≤ (2⁻¹)^(2^j) := pow_le_pow_left₀ zero_le small _
    _ ≤ _ := pow_le_pow_of_le_one zero_le (by simp) Nat.lt_two_pow_self.le

theorem fault_term (j : ℕ) : ((room b j)^4*many (scale b) j:ℕ)*X^(2^j-1) ≤ (H:ℝ≥0∞)^21*(2⁻¹:ℝ≥0∞)^j := by
  have two : j ≤ 2^j-1 := by have := two_pow_ge j; omega
  calc _ ≤ ((H^(21*2^j):ℕ):ℝ≥0∞)*X^(2^j-1) := mul_le_mul_left (by exact_mod_cast hH j) _
    _ = (H:ℝ≥0∞)^21*((H:ℝ≥0∞)^21*X)^(2^j-1) := by
      push_cast
      rw [mul_pow,← pow_mul,← mul_assoc,← pow_add]
      congr 2
      have : 1 ≤ 2^j := Nat.one_le_two_pow
      omega
    _ ≤ (H:ℝ≥0∞)^21*(2⁻¹)^(2^j-1) := mul_le_mul_right (pow_le_pow_left₀ zero_le small _) _
    _ ≤ _ := mul_le_mul_right (pow_le_pow_of_le_one zero_le (by simp) two) _
end

section
variable {m q d M g : ℕ} {Tr : MarkedRule q} {F : Field (q+1) d} {s : Word d} {P : Seven.Wide.Noise (bits m q)} {X I : ℝ≥0∞}

/-- **The probability of a wrong letter**, off the event that the box is not under control. -/
theorem bad_cost (pass : Passes Tr F) (hM : 16000004 ≤ M) (hg : 0 < g) {a : Word (q+1)} (ha : read F a = s)
    (leafs : ∀ p : Tile, covers P (hold M g p) {w | p ∈ Dirty Tr M g w} X)
    (moves_ : ∀ (y : ℤ) (n : ℕ), covers P {z | z = (y,(n:Time)+1)} {w | ¬legal m Tr w y n} I)
    {μ : Measure (Paths (bits m q))} [IsProbabilityMeasure μ] (r : Obeys line P μ)
    {b : ℕ → ℕ} (b0 : 100 ≤ b 0) {H : ℕ} (H1 : 1 ≤ H) (hH : ∀ j, (room b j)^4*many (scale b) j ≤ H^(21*2^j)) (small : (H:ℝ≥0∞)^21*X ≤ 2⁻¹)
    {N L J : ℕ} {x : ℤ} (hJ : (scale b).rho J+1 ≤ L) (deep : L+20 ≤ N/rows M g) :
    μ {w | bad F s w N x ∧ (∀ y, w 0 y = Machine.init m a) ∧
      ∀ y i, near (L+5) (tileOf M g x N) (tileOf M g y (i*g)) → bad F s w (i*g) y →
        ∀ z, near 50 (tileOf M g y (i*g)) z → Explained (scale b) clash (Dirty Tr M g w) z} ≤
      2*2⁻¹^J + (rows M g:ℕ)*I*(2*(H:ℝ≥0∞)^21) := by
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
  have hU (j) : μ (U j) ≤ 2⁻¹^j := by
    refine (rank_cost leafs r S j _ Z).trans (le_trans ?_ (rank_term hH small j))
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
  · refine (measure_iUnion_le _).trans ((tsum_le_tsum fun j => hU (J+j)).trans (half_sum J).le)
  · refine (measure_iUnion_le _).trans ((tsum_le_tsum hV).trans ?_)
    have e := half_sum 0
    simp only [zero_add,pow_zero,mul_one] at e
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,e,mul_comm ((H:ℝ≥0∞)^21)]
end

end
end Strong32
#print axioms Strong32.bad_cost
