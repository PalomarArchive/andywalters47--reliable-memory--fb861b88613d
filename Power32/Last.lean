module

public import Power32.Chance
public import Strong32.Last

/-! Theorem 3.2 with a power of the time, step 2. For every exponent there is one rate matrix whose error is at most
t^(-c) + C·ε at all late times. `Strong32.slice` and `Strong32.strongest_of` are repeated with two changes: the price of the
large trees is not weakened, and growth may be asked to succeed up to any power of the time. In addition the
set of states with the right color in all three letters is shown to be closed under the rates. -/

@[expose] public section

namespace Strong32
open MeasureTheory Filter Topology Cont32 Cont32.Machine Gacs.Paper
open Gacs.Strong (Word Triple Field Runs Rectangles read line)
open Seven (Paths MarkedRule exactly)
open Gacs.Paper.SelfOrg (Bottom)
open scoped Classical NNReal ENNReal
noncomputable section

/-! ### The time curve -/

/-- As `decay`, with the double exponential and a free exponent. -/
def decay' (b : ℕ → ℕ) (M : ℕ) (c : ℝ) (K : ℕ) : ℝ :=
  if fits b K 0 then 2*(1/2)^(2^(rank b K))+(M+4:ℕ)*((K:ℝ)^2*((K:ℝ)/2)^(-c)) else 1

/-- The rank grows at least like the root of the logarithm of the time. -/
theorem rank_room {b : ℕ → ℕ} {E : ℕ} (hE : 1 ≤ E) (hb : ∀ j, b j ≤ E^((j+1)^2)) {K : ℕ} (h : fits b K 0) :
    K ≤ (400*E)^((rank b K+2)^2) := by
  have f := rank_fits b h
  set J := rank b K with hJ
  have no : ¬fits b K (J+1) := by
    refine Nat.findGreatest_is_greatest (k := J+1) (P := fits b K) (n := K) (Nat.lt_succ_self (rank b K)) ?_
    have := rho_tall b J
    unfold fits at f
    omega
  have l := ladder_le hE hb (J+1)
  have r : (scale b).rho (J+1) ≤ (40*E)^((J+2)^2) := (Nat.le_add_left _ _).trans l
  unfold fits at no
  have p : 1 ≤ (40*E)^((J+2)^2) := Nat.one_le_pow _ _ (by omega)
  have t : 1000 ≤ 10^((J+2)^2) := by
    calc 1000 ≤ 10^4 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  calc K ≤ 1000*(40*E)^((J+2)^2) := by omega
    _ ≤ 10^((J+2)^2)*(40*E)^((J+2)^2) := Nat.mul_le_mul_right _ t
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- A power of the logarithm is small against the exponential. -/
theorem square_small (g : ℝ) : ∀ᶠ J : ℕ in atTop, g*((J:ℝ)+2)^2+3 ≤ 2^J := by
  have a : Tendsto (fun J : ℕ => (J:ℝ)^2/(2:ℝ)^J) atTop (𝓝 0) := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
  obtain ⟨A,hA⟩ : ∃ A, A = abs g := ⟨_,rfl⟩
  have A0 : 0 ≤ A := hA ▸ abs_nonneg g
  have q : 0 < 1/(A*9+3) := by positivity
  filter_upwards [a.eventually (gt_mem_nhds q),eventually_ge_atTop 1] with J h one
  have j1 : (1:ℝ) ≤ J := by exact_mod_cast one
  have p : (0:ℝ) < 2^J := by positivity
  rw [div_lt_div_iff₀ p (by positivity),one_mul] at h
  have s : ((J:ℝ)+2)^2 ≤ 9*(J:ℝ)^2 := by nlinarith
  have t : g*((J:ℝ)+2)^2 ≤ A*(9*(J:ℝ)^2) := (mul_le_mul_of_nonneg_right (hA ▸ le_abs_self g) (by positivity)).trans
    (mul_le_mul_of_nonneg_left s A0)
  nlinarith

theorem decay_power {b : ℕ → ℕ} {E : ℕ} (hE : 1 ≤ E) (hb : ∀ j, b j ≤ E^((j+1)^2)) {c d : ℝ} (hd : 0 < d) (hc : d+2 < c) (M : ℕ) :
    ∀ᶠ K : ℕ in atTop, decay' b M c K ≤ (4*(K:ℝ))^(-d) := by
  have E1 : (1:ℝ) ≤ E := by exact_mod_cast hE
  have L0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let g : ℝ := d*Real.log (1600*E)/Real.log 2
  have g0 : 0 ≤ d*Real.log (1600*E) := mul_nonneg hd.le (Real.log_nonneg (by linarith))
  have e1 := (rank_tendsto b).eventually (square_small g)
  have e2 : Tendsto (fun K : ℕ => (K:ℝ)^(-(c-2-d))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < c-2-d by linarith)).comp tendsto_natCast_atTop_atTop
  have q : 0 < 1/(2*((M+4:ℕ):ℝ)*2^c*4^d) := by positivity
  filter_upwards [e1,e2.eventually (gt_mem_nhds q),eventually_ge_atTop (4*((scale b).rho 0+30)),eventually_ge_atTop 1] with K a e big one
  have fit : fits b K 0 := by unfold fits; omega
  have K1 : (1:ℝ) ≤ K := by exact_mod_cast one
  have K0 : (0:ℝ) < K := by linarith
  have T0 : 0 < (4*(K:ℝ))^(-d) := Real.rpow_pos_of_pos (by linarith) _
  rw [decay',ite_eq_left fit]
  have first : 2*(1/2:ℝ)^(2^(rank b K)) ≤ (4*(K:ℝ))^(-d)/2 := by
    set J := rank b K
    have r : (K:ℝ) ≤ (400*E)^((J+2)^2) := by exact_mod_cast rank_room hE hb fit
    have r' : 4*(K:ℝ) ≤ (1600*E)^((J+2)^2) := by
      have four : (4:ℝ) ≤ 4^((J+2)^2) := le_self_pow₀ (by norm_num) (by positivity)
      calc 4*(K:ℝ) ≤ 4^((J+2)^2)*(400*E)^((J+2)^2) := mul_le_mul four r K0.le (by positivity)
        _ = _ := by rw [← mul_pow]; congr 1; ring
    have l : Real.log (4*(K:ℝ)) ≤ ((J:ℝ)+2)^2*Real.log (1600*E) := by
      have := Real.log_le_log (by linarith) r'
      rw [Real.log_pow] at this
      push_cast at this; exact this
    have h : 2*(1/2:ℝ)^(2^J)*2 = Real.exp (Real.log 2*(2-2^J)) := by
      rw [← Real.rpow_def_of_pos (by norm_num),show (2:ℝ)-2^J = ((2:ℕ):ℝ)-((2^J:ℕ):ℝ) by push_cast; ring,
        Real.rpow_sub (by norm_num),Real.rpow_natCast,Real.rpow_natCast,one_div,inv_pow]
      ring
    have k : Real.log 2*(2-2^J) ≤ Real.log (4*(K:ℝ))*(-d) := by
      have a' : g*((J:ℝ)+2)^2*Real.log 2+2*Real.log 2 ≤ 2^J*Real.log 2 := by nlinarith
      have ge : g*Real.log 2 = d*Real.log (1600*E) := by simp only [g]; field_simp
      have := mul_le_mul_of_nonneg_left l hd.le
      nlinarith
    have : 2*(1/2:ℝ)^(2^J)*2 ≤ (4*(K:ℝ))^(-d) := by
      rw [h,Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.mpr k
    linarith
  have second : ((M+4:ℕ):ℝ)*((K:ℝ)^2*((K:ℝ)/2)^(-c)) ≤ (4*(K:ℝ))^(-d)/2 := by
    have m0 : (0:ℝ) < ((M+4:ℕ):ℝ) := by positivity
    have x : ((K:ℝ)/2)^(-c) = (K:ℝ)^(-c)*2^c := by
      rw [div_eq_mul_inv,Real.mul_rpow K0.le (by norm_num),Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_inv]
    have y : (4*(K:ℝ))^(-d) = (4^d)⁻¹*(K:ℝ)^(-d) := by rw [Real.mul_rpow (by norm_num) K0.le,Real.rpow_neg (by norm_num)]
    have z : (K:ℝ)^2*(K:ℝ)^(-c) = (K:ℝ)^(-(c-2-d))*(K:ℝ)^(-d) := by
      rw [← Real.rpow_natCast,← Real.rpow_add K0,← Real.rpow_add K0]; congr 1; push_cast; ring
    have kd : 0 < (K:ℝ)^(-d) := Real.rpow_pos_of_pos K0 _
    have p2 : (0:ℝ) < 2^c := by positivity
    have p4 : (0:ℝ) < 4^d := by positivity
    calc _ = ((M+4:ℕ):ℝ)*2^c*((K:ℝ)^(-(c-2-d)))*(K:ℝ)^(-d) := by rw [x]; linear_combination (((M+4:ℕ):ℝ)*2^c)*z
      _ ≤ ((M+4:ℕ):ℝ)*2^c*(1/(2*((M+4:ℕ):ℝ)*2^c*4^d))*(K:ℝ)^(-d) := by gcongr
      _ = _ := by rw [y]; field_simp
  linarith

theorem dwells_ge {t : ℝ≥0} (h : 12 ≤ (t:ℝ)) : (t:ℝ) ≤ 4*(dwells t:ℝ) := by
  have a := Nat.lt_floor_add_one ((t:ℝ)/2)
  have b : 2 ≤ ⌊(t:ℝ)/2⌋₊ := Nat.le_floor (by push_cast; linarith)
  have c : (dwells t:ℝ) = (⌊(t:ℝ)/2⌋₊:ℝ)-2 := by unfold dwells; push_cast [b]; ring
  rw [c]; linarith

theorem eventually_small {c d : ℝ} (hd : 0 < d) (lt : d+2 < c) {f : Eleven.Layout} (fund : Eleven.funded f) (M : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ≥0, T ≤ t → decay' (trust f) M c (dwells t) ≤ (t:ℝ)^(-d) := by
  have e := decay_power (Nat.mul_pos (by norm_num) (pow_pos (by have := f.large; omega) _)) (trust_le f fund) hd lt M
  have a := dwells_tendsto.eventually e
  obtain ⟨T,h⟩ := eventually_atTop.mp (a.and (eventually_ge_atTop 12))
  refine ⟨max T 1,by positivity,fun t ht => ?_⟩
  obtain ⟨p,q⟩ := h t (by exact_mod_cast (le_max_left (T:ℝ) 1).trans ht)
  have q' : (12:ℝ) ≤ t := by exact_mod_cast q
  exact p.trans (Real.rpow_le_rpow_of_nonpos (by linarith) (dwells_ge q') (by linarith))

/-! ### The states with the right color -/

/-- The letter shown and both copies have the color `s`. -/
def clean {m q d : ℕ} (F : Field (q+1) d) (s : Word d) : Set (Word (bits m q)) :=
  {y | read F (out m y) = s ∧ read F (code m y).2.2.1 = s ∧ read F (code m y).2.2.2 = s}

theorem clean_init {m q d : ℕ} {F : Field (q+1) d} {s : Word d} {a : Word (q+1)} (h : read F a = s) : init m a ∈ clean (m := m) F s := by
  simp [clean,out,Machine.init,h]

theorem clean_closed {m q d : ℕ} {Tr : MarkedRule q} {F : Field (q+1) d} {s : Word d} (pass : Passes Tr F) (big : 1 ≤ m)
    (r : Triple (bits m q)) (y : Word (bits m q)) (h : r.1 ∈ clean F s ∧ r.2.1 ∈ clean F s ∧ r.2.2 ∈ clean F s)
    (p : (rates m Tr big).entry r y ≠ 0) : y ∈ clean F s := by
  have p : ∑ j : Bool, (if y = move m Tr r j then (2^m/2:ℝ) else 0) ≠ 0 := p
  obtain ⟨j,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero p
  have e : y = move m Tr r j := by by_contra n; exact e (ite_eq_right n)
  obtain ⟨l,⟨a,b,c⟩,k⟩ := h
  have o := out_move (m := m) (Tr := Tr) r j
  have st := store_move (m := m) (Tr := Tr) r j
  rw [e]
  refine ⟨?_,?_,?_⟩
  · rw [o]; split
    · rcases pass ((code m r.2.1).2.2.1,out m r.2.1,(code m r.2.1).2.2.2) j with h|h|h
      · exact h.trans a
      · exact h.trans b
      · exact h.trans c
    · exact a
  · rw [st]; split
    · exact l.1
    · exact b
  · rw [st]; split
    · exact k.1
    · exact c

/-! ### One slice -/
variable {b : ℕ → ℕ}

/-- One slice, for every place at or after K dwell periods. -/
theorem slice_sharp {c : ℝ} (hc : 2 < c) {B : Bottom} (paid_ : Eleven.funded B.plan) (pass : Passes B.tr B.color) {M m g : ℕ} {big : 1 ≤ m} {δ e : ℝ}
    {R : Rates (bits m B.q)} (h : smallStep R δ) (sl : Slice M g δ) (nr : Near B.tr big R M e)
    (time : ((rows M g:ℕ):ℝ)*δ ≤ 2) {H : ℕ} (H1 : 1 ≤ H)
    (hH : ∀ j, (room (trust B.plan) j)^4*many (scale (trust B.plan)) j ≤ H^(21*2^j))
    (small : leaf m M g (δ*spread m B.q e) ≤ 1/(2*(H:ℝ)^21))
    (strikes : Strikes (clock m M g sl.big sl.parts).ground B c)
    {η : ℝ} (η0 : 0 < η) (η1 : η ≤ (SelfOrg.limit c B.plan)^2)
    (priced : Cell.Priced (clock m M g sl.big sl.parts) B.tr (exactly (discretize R h)) η)
    {s : Word 1} {μ : Measure (Paths (bits m B.q))}
    (run : Rectangles line (discretize R h) (Machine.init m (B.init s)) 0 μ)
    {N K : ℕ} (x : ℤ) (deep : K ≤ N/rows M g) :
    μ.real {w | read B.color (out m (w N x)) ≠ s} ≤ decay' (trust B.plan) M c K + 4*(H:ℝ)^21*spread m B.q e := by
  have : IsProbabilityMeasure μ := run.1
  have H1R : (1:ℝ) ≤ H := by exact_mod_cast H1
  have sp0 := spread_nonneg nr
  rw [decay']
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
  let G : Set (Paths (bits m B.q)) := {w | ∃ p ∈ C, w ∈ (Y (p.2*g) p.1)ᶜ}
  let E : Set (Paths (bits m B.q)) := {w | bad B.color s w N x ∧ (∀ y, w 0 y = Machine.init m (B.init s)) ∧
      ∀ y i, near (L+5) (tileOf M g x N) (tileOf M g y (i*g)) → bad B.color s w (i*g) y →
        ∀ z, near 50 (tileOf M g y (i*g)) z → Explained (scale (trust B.plan)) clash (Dirty B.tr M g w) z}
  have sub : ∀ᵐ w ∂μ, w ∈ {w | read B.color (out m (w N x)) ≠ s} → w ∈ E ∪ G := by
    filter_upwards [hit,run.2.1] with w hw st bad_
    by_cases k0 : w ∈ G
    · exact .inr k0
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
      exact k0 ⟨_,mem,z⟩
    exact explained hM hg paid_ big B.marked (hw (i*g) y (Nat.mul_pos i0 hg) inY by_)
  have leafs := leaf_paid h sl nr
  have moves_ := fun y n => illegal_paid h nr y n
  have x0 : (H:ℝ≥0∞)^21*ENNReal.ofReal (leaf m M g (δ*spread m B.q e)) ≤ 2⁻¹ := by
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal small) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by linarith),← ENNReal.ofReal_mul (by positivity),
      show (H:ℝ)^21*(1/(2*(H:ℝ)^21)) = 2⁻¹ by field_simp,ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have c1 : μ E ≤ 2*2⁻¹^(2^J) + (rows M g:ℕ)*ENNReal.ofReal (δ*spread m B.q e)*(2*(H:ℝ≥0∞)^21) :=
    bad_cost_sharp pass hM hg (B.initial s) leafs moves_ run.2.2 (show 100 ≤ trust B.plan 0 by unfold trust; omega) H1 hH x0
      (show (scale (trust B.plan)).rho J+1 ≤ L by omega) (show L+20 ≤ N/rows M g by omega)
  have i0 : 0 ≤ δ*spread m B.q e := mul_nonneg h.1.le sp0
  have c1' : μ.real E ≤ 2*(1/2)^(2^J) + 4*(H:ℝ)^21*spread m B.q e := by
    have q : μ.real E ≤ 2*(1/2)^(2^J) + (rows M g:ℕ)*(δ*spread m B.q e)*(2*(H:ℝ)^21) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (c1.trans (real_form (2^J) _ H i0).le)
    refine q.trans (add_le_add le_rfl ?_)
    calc _ = (((rows M g:ℕ):ℝ)*δ)*(spread m B.q e*(2*(H:ℝ)^21)) := by ring
      _ ≤ 2*(spread m B.q e*(2*(H:ℝ)^21)) := mul_le_mul_of_nonneg_right time (by positivity)
      _ = _ := by ring
  have K0 : 120 ≤ K := by omega
  have KR : (120:ℝ) ≤ K := by exact_mod_cast K0
  have c2 : μ.real G ≤ (M+4:ℕ)*((K:ℝ)^2*((K:ℝ)/2)^(-c)) := by
    have each : ∀ p ∈ C, μ.real (Y (p.2*g) p.1)ᶜ ≤ ((K:ℝ)/2)^(-c) := by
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
      exact Real.rpow_le_rpow_of_nonpos (by linarith) low (by linarith)
    have e' : G = ⋃ p ∈ C, (Y (p.2*g) p.1)ᶜ := by
      ext w
      constructor
      · rintro ⟨p,hp,h⟩; exact Set.mem_iUnion₂.mpr ⟨p,hp,h⟩
      · intro h; obtain ⟨p,hp,h⟩ := Set.mem_iUnion₂.mp h; exact ⟨p,hp,h⟩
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
    calc _ ≤ (K:ℝ)^2*(M+4:ℕ)*((K:ℝ)/2)^(-c) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by ring
  have total : μ.real {w | read B.color (out m (w N x)) ≠ s} ≤ μ.real (E ∪ G) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  linarith [measureReal_union_le (μ := μ) E G]

/-- What is proved here: one matrix, a closed set of clean states for every message, and a power of the time. -/
def Powered (d : ℝ) : Prop :=
  ∃ (q k : ℕ) (R : Rates q) (F : Field q k) (C δ : ℝ) (f : ℝ≥0 → ℝ), 0 < C ∧ 0 < δ ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ≥0, T ≤ t → f t ≤ (t:ℝ)^(-d)) ∧
    ∀ s : Word k, ∃ (a : Word q) (V : Set (Word q)), read F a = s ∧ a ∈ V ∧ (∀ y ∈ V, read F y = s) ∧
    (∀ r y, (r.1 ∈ V ∧ r.2.1 ∈ V ∧ r.2.2 ∈ V) → R.entry r y ≠ 0 → y ∈ V) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ R' : Rates q, nearRates R R' ε → (∃ ν, Continuous.Limit R' a ν) ∧
      ∀ ν, Continuous.Limit R' a ν → ∀ (x : ℤ) (t : ℝ≥0), 0 < t → ν.real {w | read F (w t x) ≠ s} < f t + C*ε

/-- From memory on every ground. -/
theorem powered_of {κ d : ℝ} (pos : 0 < d) (lt : d+2 < κ) (memory : ∃ B : Bottom, Eleven.funded B.plan ∧ Passes B.tr B.color ∧
    ∀ G : Ground, Moved.Gacs.Paper.SelfOrg.Fine G B.plan → Strikes G B κ) : Powered d := by
  have hκ : 2 < κ := by linarith
  obtain ⟨B,fund,pass,strikes⟩ := memory
  obtain ⟨H,H1,hH⟩ := funded_ladder (b := trust B.plan) (E := 10^20*B.plan.R^12)
    (Nat.mul_pos (by norm_num) (pow_pos (by have := B.plan.large; omega) _)) (trust_le B.plan fund)
  have H1R : (1:ℝ) ≤ H := by exact_mod_cast H1
  obtain ⟨_,l0,l1,_⟩ := SelfOrg.limit_bounds κ B.plan
  obtain ⟨A,hA⟩ : ∃ A, A = 80000*(2*B.plan.K+1) := ⟨_,rfl⟩
  obtain ⟨m,big,e,e0,sim⟩ := tuned B.marked (ε := (SelfOrg.limit κ B.plan)^2) (by positivity) (pow_le_one₀ l0.le l1)
    (8*A+16000004) (by omega) (X := 1/(2*(H:ℝ)^21)) (by positivity)
  have W : (0:ℝ) < Fintype.card (Word (bits m B.q)) := by exact_mod_cast Fintype.card_pos
  let c := 4*(H:ℝ)^21*Fintype.card (Word (bits m B.q))
  have c0 : 0 < c := by positivity
  refine ⟨_,1,Machine.rates m B.tr big,lifted m B.color,c+1,e,fun t => decay' (trust B.plan) (8*A+16000004) κ (dwells t),by linarith,e0,
    eventually_small pos lt fund _,fun s => ⟨Machine.init m (B.init s),clean B.color s,?_,?_,fun y h => h.1,fun r y => clean_closed pass big r y,
      fun ε ε0 εe R near => ⟨Continuous.exists_all _ _ _,fun ν hν x t tp => ?_⟩⟩⟩
  · rw [read_lifted,Machine.out_init]; exact B.initial s
  · exact clean_init (B.initial s)
  obtain ⟨δ₀,δp,all⟩ := sim ε εe R near
  have bound (δ : ℝ) (h : smallStep R δ) (le : δ ≤ δ₀) (μ) (run : Runs line (discretize R h) (Machine.init m (B.init s)) μ) :
      μ.real {w | read (lifted m B.color) (w ⌊(t:ℝ)/δ⌋₊ x) ≠ s} ≤ decay' (trust B.plan) (8*A+16000004) κ (dwells t)+c*ε := by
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
    have z := slice_sharp hκ fund pass h sl nr time H1 hH lf (strikes _ fine) (by positivity) le_rfl price rect x (dwells_le (t := t) h.1 u0 time)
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

theorem powered_blocks (grow : ∀ G : Ground, Carried.Gacs.Paper.Race.BlockGrowth G)
    (origin : ∀ G : Ground, Carried.Gacs.Paper.Race.OriginTrace G) {d : ℝ} (pos : 0 < d) : Powered d :=
  let a : Frontier.Goal := ⟨d+3,by linarith⟩
  powered_of pos (κ := d+3) (by linarith) ⟨(Frontier.Assembly.receiver.design a).base,(Frontier.Assembly.receiver.margins a).ready.funds,
    chip_passes _,fun G fine => blockStrikes G (grow G) (origin G) a fine⟩

end
end Strong32
#print axioms Strong32.slice_sharp
#print axioms Strong32.powered_blocks
