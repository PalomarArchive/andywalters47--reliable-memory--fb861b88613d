module

public import Paper.Cone
public import Paper.ConeRates
public import Power32.Last
public import Strong32.Theorem
public import Race33.RingHue

/-! # Theorems D and E

Theorem E combines two estimates. A wrong message at time `n` needs an error in the light cone, which costs at most `n² ε`
(`Paper/Cone.lean`). This is good at early times. At late times Theorem A gives `n^(-c) + C ε`. The two meet at the time
`ε^(-1/(c+2))`, where both are about `ε^(c/(c+2))`. In continuous time the light cone is replaced by the bounds of
`Paper/ConeRates.lean`, which also remove the restriction to late times in `Strong32.powered_blocks`. -/

@[expose] public section

namespace Memory
open MeasureTheory Filter Topology
open scoped Classical NNReal
noncomputable section

/-! ## Powers of the noise -/

/-- The time at which the two estimates meet. -/
def meet (c ε : ℝ) : ℝ := ε^(-(1/(c+2)))

section Meet
variable {c ε : ℝ} (hc : 0 < c) (e0 : 0 < ε)
include e0
theorem meet_pos : 0 < meet c ε := Real.rpow_pos_of_pos e0 _
include hc
theorem meet_one (e1 : ε ≤ 1) : 1 ≤ meet c ε := Real.one_le_rpow_of_pos_of_le_one_of_nonpos e0 e1 (by
  have : 0 < 1/(c+2) := by positivity
  linarith)
theorem meet_square : (meet c ε)^2*ε = ε^(c/(c+2)) := by
  rw [meet,← Real.rpow_natCast,← Real.rpow_mul e0.le]
  nth_rewrite 2 [← Real.rpow_one ε]
  rw [← Real.rpow_add e0]; congr 1; push_cast; field_simp; ring
theorem meet_power : (meet c ε)^(-c) = ε^(c/(c+2)) := by
  rw [meet,← Real.rpow_mul e0.le]; congr 1; field_simp
theorem meet_late {t : ℝ} (h : meet c ε ≤ t) : t^(-c) ≤ ε^(c/(c+2)) := by
  rw [← meet_power hc e0]
  exact Real.rpow_le_rpow_of_nonpos (meet_pos e0) h (by linarith)
end Meet

/-- A constant is absorbed by a small loss in the exponent. -/
theorem absorb (A : ℝ) {β θ : ℝ} (h : β < θ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ δ → A*ε^θ ≤ ε^β := by
  have g : 0 < θ-β := by linarith
  have B : 0 < max A 1 := lt_max_of_lt_right one_pos
  refine ⟨min 1 ((1/max A 1)^(1/(θ-β))),lt_min one_pos (by positivity),min_le_left _ _,fun ε e0 le => ?_⟩
  have s : ε^(θ-β) ≤ 1/max A 1 := by
    refine (Real.rpow_le_rpow e0.le (le.trans (min_le_right _ _)) g.le).trans (le_of_eq ?_)
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel g.ne',Real.rpow_one]
  have t : ε^θ = ε^(θ-β)*ε^β := by rw [← Real.rpow_add e0]; congr 1; ring
  have p : 0 < ε^β := Real.rpow_pos_of_pos e0 _
  calc A*ε^θ ≤ max A 1*ε^θ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos e0 _).le
    _ = (max A 1*ε^(θ-β))*ε^β := by rw [t]; ring
    _ ≤ (max A 1*(1/max A 1))*ε^β := by gcongr
    _ = _ := by rw [mul_one_div_cancel B.ne',one_mul]

/-- The exponent to use for a given `β`. -/
theorem exponent {β : ℝ} (h : β < 1) : ∃ c : ℝ, 1 < c ∧ β < c/(c+2) ∧ c/(c+2) < 1 := by
  have m : max β 0 < 1 := max_lt h one_pos
  have g : 0 < 1-max β 0 := by linarith
  have b0 := le_max_right β 0
  have b1 := le_max_left β 0
  have q : 4 ≤ 4/(1-max β 0) := by rw [le_div_iff₀ g]; linarith
  refine ⟨4/(1-max β 0)-2,by linarith,?_,?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    have : (1-max β 0)*(4/(1-max β 0)) = 4 := by field_simp
    nlinarith
  · rw [div_lt_one (by linarith)]; linarith

/-! ## Discrete time -/

section Discrete
variable {q d : ℕ}

/-- The rule never changes a message: from three cells with the message `s` it leads to a cell with the message `s`. -/
def Keeps (P : Matrix q) (F : Field q d) : Prop := ∀ s, Closed P {y | read F y = s}

/-- The matrix of Theorems A and B keeps the message. -/
theorem one_matrix_keeps (c : ℝ) (hc : 1 < c) : ∃ (q d : ℕ) (P : Matrix q) (F : Field q d), RemembersEverywhere P F c ∧ Keeps P F := by
  let a : Gacs.Paper.Frontier.Goal := ⟨c,hc⟩
  let D := Gacs.Paper.Frontier.Assembly.receiver.design a
  have all := Gacs.Paper.RingRace.all_of_machine hc (o := D.qread)
    ⟨Gacs.Paper.Frontier.Assembly.receiver.margins a,Gacs.Paper.Frontier.Assembly.receiver.hardware a,
      Gacs.Paper.Frontier.Assembly.receiver.uniformAt a,fun t => ⟨Gacs.Paper.Race.base.physical a t,
        Gacs.Paper.Race.base.localTransport a t,Gacs.Paper.Race.blockDevelopment Gacs.Paper.Race.blockGrowth
          (fun g r init _ => Gacs.Paper.Frontier.originTraceProved g r init) a t⟩⟩
  refine ⟨_,1,.ofLib (Gacs.Paper.Seven.fair D.base.tr),.ofLib D.base.color,all,?_⟩
  intro s r y i p
  have p : ((if Gacs.Paper.Seven.attach (D.base.tr r) false = y then (1/2:ℝ) else 0) +
      if Gacs.Paper.Seven.attach (D.base.tr r) true = y then (1/2:ℝ) else 0) ≠ 0 := p
  obtain ⟨j,e⟩ : ∃ j, Gacs.Paper.Seven.attach (D.base.tr r) j = y := by
    by_contra no
    push Not at no
    exact p (by rw [ite_eq_right (no false),ite_eq_right (no true),add_zero])
  obtain ⟨l,m,k⟩ := i
  rcases Strong32.chip_passes _ r j with h|h|h <;> rw [e] at h
  · exact h.trans m
  · exact h.trans l
  · exact h.trans k

/-- At all times at once. -/
theorem uniform {P : Matrix q} {F : Field q d} {c : ℝ} (hc : 0 < c) (keep : Keeps P F) {s : State d} {a : State q}
    (start : read F a = s) {C ε : ℝ} (C0 : 0 ≤ C) (e0 : 0 < ε) {μ : Measure (History ℤ q)} (h : Noisy line P a ε μ)
    (late : LineBound F s c C ε μ) (x : ℤ) (n : ℕ) : μ.real {w | read F (w n x) ≠ s} ≤ ε^(c/(c+2)) + C*ε := by
  have p := (mul_nonneg C0 e0.le)
  by_cases l : (n:ℝ) ≤ meet c ε
  · refine (cone (X := ℤ) h (keep s) start n x).trans ?_
    have : (n:ℝ)^2*ε ≤ (meet c ε)^2*ε := by gcongr
    rw [meet_square hc e0] at this
    linarith
  · have l := not_le.mp l
    have n0 : 0 < n := by exact_mod_cast (meet_pos (c := c) e0).trans l
    exact (late x n n0).le.trans (add_le_add (meet_late hc e0 l.le) le_rfl)

/-- On a ring of `N` cells the message is wrong at time `n` with probability at most `min(n², nN) ε`. For fixed `n` and `N` this
tends to zero with the noise, unlike the bound of Theorem B. -/
theorem early_ring {N : ℕ} [NeZero N] {P : Matrix q} {F : Field q d} (keep : Keeps P F) {s : State d} {a : State q}
    (start : read F a = s) {ε : ℝ} {μ : Measure (History (ZMod N) q)} (h : Noisy (ring N) P a ε μ)
    (x : ZMod N) (n : ℕ) : μ.real {w | read F (w n x) ≠ s} ≤ min ((n:ℝ)^2) (n*N) * ε := by
  rcases min_choice ((n:ℝ)^2) (n*N) with k|k <;> rw [k]
  · exact cone (X := ZMod N) h (keep s) start n x
  · exact cone_ring h (keep s) start n x

/-- **Theorem E, discrete time.** -/
theorem theoremE : TheoremE := by
  intro β hβ
  obtain ⟨c,c1,lo,hi⟩ := exponent hβ
  obtain ⟨q,d,P,F,⟨C,δ,_,_,C0,δ0,δ1,_,_,spec⟩,keep⟩ := one_matrix_keeps c c1
  have c0 : 0 < c := by linarith
  let k := Gacs.Strong.scale q
  have k1 : 1 ≤ k := Gacs.Strong.scale_ge q
  obtain ⟨η,η0,η1,small⟩ := absorb ((1+C)*k) lo
  refine ⟨q,d,P,F,min η (δ/k),lt_min η0 (by positivity),fun s => ?_⟩
  obtain ⟨a,start,ok⟩ := spec s
  have wide (ε : ℝ) (e0 : 0 < ε) (le : ε ≤ min η (δ/k)) (ε' : ℝ) (lo' : 0 < ε') (hi' : ε' ≤ k*ε) (μ) (h : Noisy line P a ε' μ)
      (x : ℤ) (n : ℕ) : μ.real {w | read F (w n x) ≠ s} ≤ ε^β := by
    have kε : k*ε ≤ δ := by
      have := le.trans (min_le_right _ _)
      rwa [le_div_iff₀ (by linarith),mul_comm] at this
    have b := uniform c0 keep start C0.le lo' h ((ok ε' lo' (hi'.trans kε)).1 μ h) x n
    refine b.trans (le_trans ?_ (small ε e0 (le.trans (min_le_left _ _))))
    have θ0 : 0 < c/(c+2) := by positivity
    have e1 : ε ≤ 1 := (le.trans (min_le_left _ _)).trans η1
    have a1 : ε'^(c/(c+2)) ≤ k*ε^(c/(c+2)) := by
      refine (Real.rpow_le_rpow lo'.le hi' θ0.le).trans ?_
      rw [Real.mul_rpow (by linarith) e0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos e0 _).le
      calc k^(c/(c+2)) ≤ k^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le k1 hi.le
        _ = k := Real.rpow_one k
    have a2 : ε ≤ ε^(c/(c+2)) := by
      calc ε = ε^(1:ℝ) := (Real.rpow_one ε).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge e0 e1 hi.le
    have a3 : C*ε' ≤ C*(k*ε^(c/(c+2))) := mul_le_mul_of_nonneg_left (hi'.trans (mul_le_mul_of_nonneg_left a2 (by linarith))) C0.le
    linarith
  refine ⟨a,start,fun ε e0 le => ⟨fun μ h => wide ε e0 le ε e0 (le_mul_of_one_le_left e0.le k1) μ h,fun Q near μ run => ?_⟩⟩
  exact wide ε e0 le (k*ε) (by positivity) le_rfl μ
    ((noisy_iff _ _ _ _ _).mpr (Gacs.Strong.near_rectangles ((trajectory_iff _ _ _ _).mp run) e0.le near))
end Discrete

/-! ## Continuous time -/

section Continuous
variable {q d : ℕ}

/-- `exp(-x)` is smaller than any power. -/
theorem exp_small (c : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-x) ≤ A*x^(-c) := by
  refine ⟨(Nat.factorial ⌈c⌉₊:ℝ),by positivity,fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  have a := Real.pow_div_factorial_le_exp x x0.le ⌈c⌉₊
  have b : x^c ≤ x^⌈c⌉₊ := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil c)
  have p : 0 < x^c := Real.rpow_pos_of_pos x0 _
  rw [div_le_iff₀ (by positivity)] at a
  rw [Real.exp_neg,Real.rpow_neg x0.le,← div_eq_mul_inv,le_div_iff₀ p,inv_mul_le_iff₀ (Real.exp_pos x)]
  exact b.trans a

/-- All perturbations have bounded rates. -/
theorem leave_le {R R' : RateMatrix q} {ε δ : ℝ} (near : NearRates R R' ε) (le : ε ≤ δ) (r : Context q) :
    R'.leave r ≤ (∑ r, R.leave r) + states q*δ := by
  have a : R'.leave r ≤ ∑ y, (R.rate r y + δ) := Finset.sum_le_sum fun y _ => by
    have := (le_abs_self _).trans (near r y).le
    linarith
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  have b : R.leave r ≤ ∑ r, R.leave r :=
    Finset.single_le_sum (f := R.leave) (fun r _ => Finset.sum_nonneg fun y _ => R.nonneg r y) (Finset.mem_univ r)
  exact a.trans (add_le_add b le_rfl)

/-- Theorem D, together with the closed set of states which is used for Theorem E. -/
theorem memory_rates (c : ℝ) (hc : 0 < c) : ∃ (q d : ℕ) (R : RateMatrix q) (F : Field q d) (C δ : ℝ), 0 < C ∧ 0 < δ ∧
    ∀ s : State d, ∃ (a : State q) (V : Set (State q)), read F a = s ∧ a ∈ V ∧ (∀ y ∈ V, read F y = s) ∧ ClosedRates R V ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ R' : RateMatrix q, NearRates R R' ε → ∀ ν, Process R' a ν →
      ∀ (x : ℤ) (t : ℝ≥0), 0 < t → ν.real {w | read F (w t x) ≠ s} < (t:ℝ)^(-c) + C*ε := by
  obtain ⟨q,d,R,F,C,δ,f,C0,δ0,⟨T,T0,small⟩,spec⟩ := Strong32.powered_blocks Gacs.growth_on_all_grounds Cont32.origin hc
  let ρ := (∑ r, (RateMatrix.ofLib R).leave r) + states q*δ
  have ρ0 : 0 ≤ ρ := add_nonneg (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun y _ => R.nonneg r y)
    (mul_nonneg states_pos.le δ0.le)
  let B := states q*Real.exp ((2*ρ+1)*T)
  have B0 : 0 < B := mul_pos states_pos (Real.exp_pos _)
  refine ⟨q,d,.ofLib R,.ofLib F,C+B,δ,by positivity,δ0,fun s => ?_⟩
  obtain ⟨a,V,start,aV,read_,cl,ok⟩ := spec s
  refine ⟨a,V,start,aV,read_,cl,fun ε e0 le R' near ν h x t t0 => ?_⟩
  have p : 0 < (t:ℝ)^(-c) := Real.rpow_pos_of_pos (by exact_mod_cast t0) _
  by_cases l : T ≤ (t:ℝ)
  · have k := (ok ε e0 le R'.toLib near).2 ν ((process_iff R' a ν).mp h) x t t0
    have := small t l
    have := mul_pos B0 e0
    refine k.trans_le ?_
    linarith
  · have l := not_le.mp l
    have k := early (R := .ofLib R) cl near (leave_le near le) h e0 ρ0 aV x t
    have : IsProbabilityMeasure ν := h.1
    have m : ν.real {w | read (Field.ofLib F) (w t x) ≠ s} ≤ ν.real {w | w t x ∉ V} :=
      measureReal_mono (fun w b v => b (read_ _ v)) (measure_ne_top _ _)
    have g : states q*Real.exp ((2*ρ+1)*t) ≤ B := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left l.le (by positivity))) states_pos.le
    have := mul_le_mul_of_nonneg_right g e0.le
    have := mul_pos C0 e0
    refine (m.trans k).trans_lt ?_
    change states q*Real.exp ((2*ρ+1)*t)*ε < _
    linarith

/-- **Theorem D.** -/
theorem theoremD : TheoremD := by
  intro c hc
  obtain ⟨q,d,R,F,C,δ,C0,δ0,spec⟩ := memory_rates c hc
  refine ⟨q,d,R,F,C,δ,C0,δ0,fun s => ?_⟩
  obtain ⟨a,_,start,_,_,_,ok⟩ := spec s
  exact ⟨a,start,fun ε e0 le R' near => ⟨process_exists R' a,fun ν h =>
    ⟨Gacs.continuous_initial ((process_iff R' a ν).mp h),ok ε e0 le R' near ν h⟩⟩⟩

/-- **Theorem E, continuous time.** -/
theorem theoremE' : TheoremE' := by
  intro β hβ
  obtain ⟨c,c1,lo,hi⟩ := exponent hβ
  have c0 : 0 < c := by linarith
  obtain ⟨q,d,R,F,C,δ,C0,δ0,spec⟩ := memory_rates c c0
  obtain ⟨A,A0,exp_⟩ := exp_small c
  let ρ := (∑ r, R.leave r) + states q*δ
  have ρ0 : 0 ≤ ρ := add_nonneg (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun y _ => R.nonneg r y)
    (mul_nonneg states_pos.le δ0.le)
  have K0 := states_pos (q := q)
  let D := (16*ρ+5)*states q+A
  have D0 : 0 < D := by positivity
  obtain ⟨η,η0,η1,small⟩ := absorb (1+C+D) lo
  refine ⟨q,d,R,F,min η δ,lt_min η0 δ0,fun s => ?_⟩
  obtain ⟨a,V,start,aV,read_,cl,ok⟩ := spec s
  refine ⟨a,start,fun ε e0 le R' near => ⟨process_exists R' a,fun ν h x t => ?_⟩⟩
  have e1 : ε ≤ 1 := (le.trans (min_le_left _ _)).trans η1
  have le' := le.trans (min_le_right _ _)
  refine le_trans ?_ (small ε e0 (le.trans (min_le_left _ _)))
  have T1 := meet_one c0 e0 e1
  have T0 := meet_pos (c := c) e0
  set θ := c/(c+2)
  have P0 : 0 < ε^θ := Real.rpow_pos_of_pos e0 _
  have a2 : ε ≤ ε^θ := by
    calc ε = ε^(1:ℝ) := (Real.rpow_one ε).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge e0 e1 hi.le
  have a3 := mul_le_mul_of_nonneg_left a2 C0.le
  by_cases l : (t:ℝ) ≤ meet c ε
  · set T := meet c ε
    let L := ⌈(8*ρ+1)*T⌉₊
    have L1 : (8*ρ+1)*T ≤ L := Nat.le_ceil _
    have L2 : (L:ℝ) < (8*ρ+1)*T+1 := Nat.ceil_lt_add_one (by positivity)
    have t0 : (0:ℝ) ≤ t := t.coe_nonneg
    have k := slowly cl near (leave_le near le') h e0 ρ0 aV L x t
    have : IsProbabilityMeasure ν := h.1
    have m : ν.real {w | read F (w t x) ≠ s} ≤ ν.real {w | w t x ∉ V} :=
      measureReal_mono (fun w b v => b (read_ _ v)) (measure_ne_top _ _)
    have one : (2*(L:ℝ)+1)*t*(states q*ε) ≤ (16*ρ+5)*states q*ε^θ := by
      rw [← meet_square c0 e0]
      have x1 : 2*(L:ℝ)+1 ≤ (16*ρ+5)*T := by nlinarith
      calc _ ≤ ((16*ρ+5)*T)*T*(states q*ε) := by gcongr
        _ = _ := by ring
    have two : Real.exp (8*ρ*t-L) ≤ A*ε^θ := by
      rw [← meet_power c0 e0]
      refine le_trans (Real.exp_le_exp.mpr ?_) (exp_ _ T1)
      have := mul_le_mul_of_nonneg_left l (show 0 ≤ 8*ρ by positivity)
      linarith
    have := mul_pos C0 P0
    calc _ ≤ _ := m.trans k
      _ ≤ (16*ρ+5)*states q*ε^θ+A*ε^θ := add_le_add one two
      _ ≤ _ := by simp only [D]; nlinarith
  · have l := not_le.mp l
    have k := ok ε e0 le' R' near ν h x t (by exact_mod_cast T0.trans l)
    have := meet_late c0 e0 l.le
    have := mul_pos D0 P0
    refine k.le.trans ?_
    linarith
end Continuous

end
end Memory
#print axioms Memory.theoremE
#print axioms Memory.theoremD
#print axioms Memory.theoremE'
