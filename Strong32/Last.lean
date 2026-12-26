module

public import Strong32.Chance
public import Strong32.Memory
public import Strong32.Tuned
public import Cont32.Slices
public import Cont32.Exists

/-! Theorem 3.2 with one fixed rate matrix, last step. One rate matrix, one field, and for every
perturbation ε below a fixed bound the error f(t) + C·ε, where f tends to zero and depends on t only. -/

@[expose] public section

namespace Strong32
open MeasureTheory Filter Topology Cont32 Cont32.Machine Gacs.Paper
open Gacs.Strong (Word Field Runs Rectangles read line)
open Seven (Paths exactly)
open Gacs.Paper.SelfOrg (Bottom)
open scoped Classical NNReal ENNReal
noncomputable section

/-! The time curve. -/
variable (b : ℕ → ℕ)

def fits (K J : ℕ) : Prop := (scale b).rho J+30 ≤ K/4
def rank (K : ℕ) : ℕ := Nat.findGreatest (fits b K) K
def decay (M K : ℕ) : ℝ := if fits b K 0 then 2*(1/2)^(rank b K)+(M+4:ℕ)*(16/(K:ℝ)^2) else 1

theorem rank_fits {K : ℕ} (h : fits b K 0) : fits b K (rank b K) := Nat.findGreatest_spec (Nat.zero_le _) h

theorem rank_tendsto : Tendsto (rank b) atTop atTop := by
  refine tendsto_atTop.mpr fun J => ?_
  filter_upwards [eventually_ge_atTop (4*((scale b).rho J+30)+J)] with K h
  exact Nat.le_findGreatest (by omega) (by unfold fits; omega)

theorem decay_tendsto (M : ℕ) : Tendsto (decay b M) atTop (𝓝 0) := by
  have a : Tendsto (fun K : ℕ => 2*(1/2:ℝ)^(rank b K)+((M+4:ℕ):ℝ)*(16/(K:ℝ)^2)) atTop (𝓝 (2*0+((M+4:ℕ):ℝ)*0)) := by
    refine ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (rank_tendsto b)).const_mul 2)).add (Tendsto.const_mul _ ?_)
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero,mul_zero,add_zero] at a
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop (4*((scale b).rho 0+30))] with K h
  rw [decay,ite_eq_left (show fits b K 0 by unfold fits; omega)]

/-- Whole dwell periods which have passed for sure. -/
def dwells (t : ℝ≥0) : ℕ := ⌊(t:ℝ)/2⌋₊-2

theorem dwells_tendsto : Tendsto dwells atTop atTop := by
  have a : Tendsto (fun t : ℝ≥0 => (t:ℝ)/2) atTop atTop := (NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_div_const (by norm_num)
  exact (tendsto_sub_atTop_nat 2).comp (tendsto_nat_floor_atTop.comp a)

theorem dwells_le {t : ℝ≥0} {δ : ℝ} (δ0 : 0 < δ) {u : ℕ} (u0 : 0 < u) (h : (u:ℝ)*δ ≤ 2) : dwells t ≤ ⌊(t:ℝ)/δ⌋₊/u := by
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast u0
  have uR : (0:ℝ) < u := by linarith
  set N := ⌊(t:ℝ)/δ⌋₊
  have a : (t:ℝ)/δ < N+1 := Nat.lt_floor_add_one _
  have b' : N < (N/u+1)*u := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) u0
  have b'' : (N:ℝ)+1 ≤ ((N/u:ℕ)+1)*u := by exact_mod_cast b'
  rw [div_lt_iff₀ δ0] at a
  have c : (t:ℝ) ≤ (((N/u:ℕ):ℝ)+1)*2 := by
    calc (t:ℝ) ≤ (N+1)*δ := a.le
      _ ≤ (((N/u:ℕ)+1)*u)*δ := mul_le_mul_of_nonneg_right b'' δ0.le
      _ = (((N/u:ℕ):ℝ)+1)*(u*δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have d : ⌊(t:ℝ)/2⌋₊ ≤ N/u+1 := by
    refine Nat.floor_le_of_le ?_
    push_cast; linarith
  have := Nat.zero_le (N/u)
  unfold dwells; omega

variable {b}

theorem real_form (J r H : ℕ) {i : ℝ} (i0 : 0 ≤ i) :
    2*2⁻¹^J + (r:ℝ≥0∞)*ENNReal.ofReal i*(2*(H:ℝ≥0∞)^21) = ENNReal.ofReal (2*(1/2)^J + (r:ℝ)*i*(2*(H:ℝ)^21)) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,
    show (1/2:ℝ) = 2⁻¹ by norm_num,ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- One slice, for every place at or after K dwell periods. -/
theorem slice {B : Bottom} (paid_ : Eleven.funded B.plan) (pass : Passes B.tr B.color) {M m g : ℕ} {big : 1 ≤ m} {δ e : ℝ}
    {R : Rates (bits m B.q)} (h : smallStep R δ) (sl : Slice M g δ) (nr : Near B.tr big R M e)
    (time : ((rows M g:ℕ):ℝ)*δ ≤ 2) {H : ℕ} (H1 : 1 ≤ H)
    (hH : ∀ j, (room (trust B.plan) j)^4*many (scale (trust B.plan)) j ≤ H^(21*2^j))
    (small : leaf m M g (δ*spread m B.q e) ≤ 1/(2*(H:ℝ)^21))
    (strikes : Strikes (clock m M g sl.big sl.parts).ground B 4)
    {η : ℝ} (η0 : 0 < η) (η1 : η ≤ (SelfOrg.limit 4 B.plan)^2)
    (priced : Cell.Priced (clock m M g sl.big sl.parts) B.tr (exactly (discretize R h)) η)
    {s : Word 1} {μ : Measure (Paths (bits m B.q))}
    (run : Rectangles line (discretize R h) (Machine.init m (B.init s)) 0 μ)
    {N K : ℕ} (x : ℤ) (deep : K ≤ N/rows M g) :
    μ.real {w | read B.color (out m (w N x)) ≠ s} ≤ decay (trust B.plan) M K + 4*(H:ℝ)^21*spread m B.q e := by
  have : IsProbabilityMeasure μ := run.1
  have H1R : (1:ℝ) ≤ H := by exact_mod_cast H1
  have sp0 := spread_nonneg nr
  rw [decay]
  split
  swap
  · exact measureReal_le_one.trans (by linarith [show 0 ≤ 4*(H:ℝ)^21*spread m B.q e by positivity])
  rename_i good
  have rk := rank_fits (trust B.plan) good
  set J := rank (trust B.plan) K
  unfold fits at rk
  have hg := sl.parts
  have hM := sl.big
  have u0 : 0 < rows M g := Nat.mul_pos (by omega) hg
  obtain ⟨Y,cheap,hit⟩ := strikes s η η0 η1 (exactly (discretize R h)) priced μ run
  let D := K/4
  let L := D-5
  let k := N/rows M g
  -- the check rows of the box
  let C : Finset (ℤ × ℕ) := Finset.Icc (x-D) (x+D) ×ˢ Finset.Ico ((k-D)*(M+4)) ((k+D+1)*(M+4))
  let G : Set (Paths (bits m B.q)) := {w | ∃ c ∈ C, w ∈ (Y (c.2*g) c.1)ᶜ}
  let E : Set (Paths (bits m B.q)) := {w | bad B.color s w N x ∧ (∀ y, w 0 y = Machine.init m (B.init s)) ∧
      ∀ y i, near (L+5) (tileOf M g x N) (tileOf M g y (i*g)) → bad B.color s w (i*g) y →
        ∀ z, near 50 (tileOf M g y (i*g)) z → Explained (scale (trust B.plan)) clash (Dirty B.tr M g w) z}
  have sub : ∀ᵐ w ∂μ, w ∈ {w | read B.color (out m (w N x)) ≠ s} → w ∈ E ∪ G := by
    filter_upwards [hit,run.2.1] with w hw st bad_
    by_cases c : w ∈ G
    · exact .inr c
    refine .inl ⟨bad_,fun y => by rw [st],fun y i nr' by_ => ?_⟩
    have L5 : L+5 = D := by omega
    rw [L5] at nr'
    have q1 : i*g/rows M g = i/(M+4) := Nat.mul_div_mul_right _ _ hg
    obtain ⟨n1,n2⟩ := nr'
    change |x-y| ≤ (D:ℤ) at n1
    change |((k:ℕ):ℤ)-((i*g/rows M g:ℕ):ℤ)| ≤ (D:ℤ) at n2
    rw [q1] at n2
    rw [abs_le] at n1 n2
    have kD : 3*D+30 ≤ k := by omega
    have mem : (y,i) ∈ C := by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega,by dsimp only; omega⟩,Finset.mem_Ico.mpr ⟨?_,?_⟩⟩
      · exact (Nat.le_div_iff_mul_le (by omega)).mp (show k-D ≤ i/(M+4) by omega)
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mp (show i/(M+4) < k+D+1 by omega)
    have i0 : 0 < i := by
      by_contra z
      have : i = 0 := by omega
      rw [this,Nat.zero_div] at n2
      omega
    have inY : w ∈ Y (i*g) y := by
      by_contra z
      exact c ⟨_,mem,z⟩
    exact explained hM hg paid_ big B.marked (hw (i*g) y (Nat.mul_pos i0 hg) inY by_)
  have leafs := leaf_paid h sl nr
  have moves_ := fun y n => illegal_paid h nr y n
  have x0 : (H:ℝ≥0∞)^21*ENNReal.ofReal (leaf m M g (δ*spread m B.q e)) ≤ 2⁻¹ := by
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal small) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by linarith),← ENNReal.ofReal_mul (by positivity),
      show (H:ℝ)^21*(1/(2*(H:ℝ)^21)) = 2⁻¹ by field_simp,ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have c1 : μ E ≤ 2*2⁻¹^J + (rows M g:ℕ)*ENNReal.ofReal (δ*spread m B.q e)*(2*(H:ℝ≥0∞)^21) :=
    bad_cost pass hM hg (B.initial s) leafs moves_ run.2.2 (show 100 ≤ trust B.plan 0 by unfold trust; omega) H1 hH x0
      (show (scale (trust B.plan)).rho J+1 ≤ L by omega) (show L+20 ≤ N/rows M g by omega)
  have i0 : 0 ≤ δ*spread m B.q e := mul_nonneg h.1.le sp0
  have c1' : μ.real E ≤ 2*(1/2)^J + 4*(H:ℝ)^21*spread m B.q e := by
    have q : μ.real E ≤ 2*(1/2)^J + (rows M g:ℕ)*(δ*spread m B.q e)*(2*(H:ℝ)^21) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (c1.trans (real_form J _ H i0).le)
    refine q.trans (add_le_add le_rfl ?_)
    calc _ = (((rows M g:ℕ):ℝ)*δ)*(spread m B.q e*(2*(H:ℝ)^21)) := by ring
      _ ≤ 2*(spread m B.q e*(2*(H:ℝ)^21)) := mul_le_mul_of_nonneg_right time (by positivity)
      _ = _ := by ring
  have K0 : 120 ≤ K := by omega
  have KR : (120:ℝ) ≤ K := by exact_mod_cast K0
  have c2 : μ.real G ≤ (M+4:ℕ)*(16/(K:ℝ)^2) := by
    have each : ∀ c ∈ C, μ.real (Y (c.2*g) c.1)ᶜ ≤ 16/(K:ℝ)^4 := by
      rintro ⟨y,i⟩ hc
      obtain ⟨_,hi⟩ := Finset.mem_product.mp hc
      obtain ⟨hi,_⟩ := Finset.mem_Ico.mp hi
      dsimp only at hi ⊢
      have kD : K ≤ 2*(k-D) := by omega
      have i0 : 0 < i := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hi
      refine (cheap (i*g) y (Nat.mul_pos i0 hg)).trans ?_
      have uR : (0:ℝ) < rows M g := by exact_mod_cast u0
      have low : (K:ℝ)/2 ≤ ((i*g:ℕ):ℝ)/((rows M g:ℕ):ℝ) := by
        rw [le_div_iff₀ uR]
        have a : (k-D)*rows M g ≤ i*g := by
          calc _ = (k-D)*(M+4)*g := by unfold rows; ring
            _ ≤ _ := Nat.mul_le_mul_right _ hi
        have a' : (((k-D:ℕ):ℝ))*rows M g ≤ ((i*g:ℕ):ℝ) := by exact_mod_cast a
        have b' : (K:ℝ) ≤ 2*((k-D:ℕ):ℝ) := by exact_mod_cast kD
        exact (mul_le_mul_of_nonneg_right (by linarith) uR.le).trans a'
      refine (Real.rpow_le_rpow_of_nonpos (by linarith) low (by norm_num)).trans (le_of_eq ?_)
      rw [Real.rpow_neg (by linarith),show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      field_simp; norm_num
    have e' : G = ⋃ c ∈ C, (Y (c.2*g) c.1)ᶜ := by
      ext w
      constructor
      · rintro ⟨c,hc,h⟩; exact Set.mem_iUnion₂.mpr ⟨c,hc,h⟩
      · intro h; obtain ⟨c,hc,h⟩ := Set.mem_iUnion₂.mp h; exact ⟨c,hc,h⟩
    have card : (C.card:ℝ) ≤ (K:ℝ)^2*(M+4:ℕ) := by
      have : C.card = (2*D+1)*((k+D+1-(k-D))*(M+4)) := by
        rw [Finset.card_product,Int.card_Icc,Nat.card_Ico,← Nat.sub_mul]
        congr 1
        omega
      have l : C.card ≤ K^2*(M+4) := by
        rw [this,← mul_assoc,sq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      exact_mod_cast l
    rw [e']
    refine (measureReal_biUnion_finset_le C _).trans ((Finset.sum_le_card_nsmul _ _ _ each).trans ?_)
    rw [nsmul_eq_mul]
    calc _ ≤ (K:ℝ)^2*(M+4:ℕ)*(16/(K:ℝ)^4) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by field_simp
  have total : μ.real {w | read B.color (out m (w N x)) ≠ s} ≤ μ.real (E ∪ G) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  linarith [measureReal_union_le (μ := μ) E G]

/-- **From memory on every ground to the strongest reading of Theorem 3.2.** -/
theorem strongest_of (memory : ∃ B : Bottom, Eleven.funded B.plan ∧ Passes B.tr B.color ∧
    ∀ G : Ground, Moved.Gacs.Paper.SelfOrg.Fine G B.plan → Strikes G B 4) : Continuous.Strongest := by
  obtain ⟨B,fund,pass,strikes⟩ := memory
  obtain ⟨H,H1,hH⟩ := funded_ladder (b := trust B.plan) (E := 10^20*B.plan.R^12)
    (Nat.mul_pos (by norm_num) (pow_pos (by have := B.plan.large; omega) _)) (trust_le B.plan fund)
  have H1R : (1:ℝ) ≤ H := by exact_mod_cast H1
  obtain ⟨_,l0,l1,_⟩ := SelfOrg.limit_bounds 4 B.plan
  obtain ⟨A,hA⟩ : ∃ A, A = 80000*(2*B.plan.K+1) := ⟨_,rfl⟩
  obtain ⟨m,big,e,e0,sim⟩ := tuned B.marked (ε := (SelfOrg.limit 4 B.plan)^2) (by positivity) (pow_le_one₀ l0.le l1)
    (8*A+16000004) (by omega) (X := 1/(2*(H:ℝ)^21)) (by positivity)
  have W : (0:ℝ) < Fintype.card (Word (bits m B.q)) := by exact_mod_cast Fintype.card_pos
  let c := 4*(H:ℝ)^21*Fintype.card (Word (bits m B.q))
  have c0 : 0 < c := by positivity
  refine ⟨_,1,Machine.rates m B.tr big,lifted m B.color,c+1,e,fun t => decay (trust B.plan) (8*A+16000004) (dwells t),by linarith,e0,
    (decay_tendsto _ _).comp dwells_tendsto,fun s => ⟨Machine.init m (B.init s),?_,fun ε ε0 εe R near => ⟨Continuous.exists_all _ _ _,fun ν hν x t tp => ?_⟩⟩⟩
  · rw [read_lifted,Machine.out_init]; exact B.initial s
  obtain ⟨δ₀,δp,all⟩ := sim ε εe R near
  have bound (δ : ℝ) (h : smallStep R δ) (le : δ ≤ δ₀) (μ) (run : Runs line (discretize R h) (Machine.init m (B.init s)) μ) :
      μ.real {w | read (lifted m B.color) (w ⌊(t:ℝ)/δ⌋₊ x) ≠ s} ≤ decay (trust B.plan) (8*A+16000004) (dwells t)+c*ε := by
    obtain ⟨g,sl,price,time,nr,lf⟩ := all δ h le
    have fine : Moved.Gacs.Paper.SelfOrg.Fine (clock m (8*A+16000004) g sl.big sl.parts).ground B.plan := by
      change 80000*(2*B.plan.K+1)*((8*A+16000004+4)*g) ≤ (80000*(2*B.plan.K+1)+1)*((8*A+16000004-4)*g)
      rw [← hA,← mul_assoc,← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      rw [show 8*A+16000004-4 = 8*A+16000000 by omega]
      nlinarith
    have rect : Rectangles line (discretize R h) (Machine.init m (B.init s)) 0 μ :=
      Gacs.Strong.table_rectangles run fun _ _ => (add_zero _).ge
    have u0 : 0 < rows (8*A+16000004) g := Nat.mul_pos (by omega) sl.parts
    have z := slice fund pass h sl nr time H1 hH lf (strikes _ fine) (by positivity) le_rfl price rect x (dwells_le (t := t) h.1 u0 time)
    refine z.trans (le_of_eq ?_)
    change _ + 4*(H:ℝ)^21*(Fintype.card (Word (bits m B.q))*ε) = _
    ring
  -- passage to the process, as in `Continuous.target`
  obtain ⟨b,bp,small⟩ := sufficiently_small R
  let δ : ℕ → ℝ := fun k => min δ₀ b / ((k:ℝ)+1)
  have mp : 0 < min δ₀ b := lt_min δp bp
  have le (k : ℕ) : δ k ≤ min δ₀ b := div_le_self mp.le (by have := k.cast_nonneg (α := ℝ); linarith)
  have hs (k : ℕ) : smallStep R (δ k) := small _ (by positivity) ((le k).trans (min_le_right _ _))
  choose μ hμ using fun k => Gacs.Strong.runs_exists line (discretize R (hs k)) (Machine.init m (B.init s))
  have zero : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (min δ₀ b)
  let F := lifted m B.color
  let S : Finset (Word (bits m B.q)) := Finset.univ.filter fun y => read F y ≠ s
  have : IsProbabilityMeasure ν := hν.1
  have conv : Tendsto (fun k => (μ k).real {w | read F (w ⌊(t:ℝ)/δ k⌋₊ x) ≠ s}) atTop
      (𝓝 (ν.real {w | read F (w t x) ≠ s})) := by
    have l (k : ℕ) : (μ k).real {w | read F (w ⌊(t:ℝ)/δ k⌋₊ x) ≠ s} =
        ∑ y ∈ S, (μ k).real {w | w ⌊(t:ℝ)/δ k⌋₊ x = y} := by
      have : IsProbabilityMeasure (μ k) := (hμ k).1
      rw [← Continuous.split (μ k) (g := fun w => w ⌊(t:ℝ)/δ k⌋₊ x) (by fun_prop) S]
      simp [S]
    have r : ν.real {w | read F (w t x) ≠ s} = ∑ y ∈ S, ν.real {w | w t x = y} := by
      rw [← Continuous.split ν (g := fun w => w t x) (by fun_prop) S]
      simp [S]
    simp only [l,r]
    refine tendsto_finsetSum _ fun y _ => ?_
    simpa using hν.2 {(t,x)} (fun _ => y) δ hs μ zero hμ
  have top := le_of_tendsto' conv fun k => bound (δ k) (hs k) ((le k).trans (min_le_left _ _)) (μ k) (hμ k)
  exact top.trans_lt (by linarith)

/-- The premises are growth and the color field on every ground, both proved elsewhere. -/
theorem strongest_blocks (grow : ∀ G : Ground, Carried.Gacs.Paper.Race.BlockGrowth G)
    (origin : ∀ G : Ground, Carried.Gacs.Paper.Race.OriginTrace G) : Continuous.Strongest :=
  let a : Frontier.Goal := ⟨4,by norm_num⟩
  strongest_of ⟨(Frontier.Assembly.receiver.design a).base,(Frontier.Assembly.receiver.margins a).ready.funds,
    chip_passes _,fun G fine => blockStrikes G (grow G) (origin G) a fine⟩

end
end Strong32
#print axioms Strong32.slice
#print axioms Strong32.strongest_blocks
