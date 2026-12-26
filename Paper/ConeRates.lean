module

public import Paper.Cone
public import Paper.Continuous

/-! # The same in continuous time

`V` is a set of states which the unperturbed rates never leave, and the process starts in `V`. Two bounds for the
probability that a cell is outside `V` at time `t`, for all `ε`-perturbations of the rates:

* `early`: at most `C ε`, with `C` growing exponentially with `t`;
* `slowly`: at most `(2L+1) t K ε + exp(8ρt - L)` for every `L`. Here `K` is the number of states and `ρ` bounds the rate at
  which a cell changes. A wrong state is due to an error within distance `L`, or it travelled farther than `L`.

Both are proved for the time-sliced automata, with constants which do not depend on the time step. -/

@[expose] public section

namespace Memory
open MeasureTheory Filter Topology
open scoped Classical NNReal
noncomputable section

variable {q d : ℕ}

/-- From a context in `V` the rates lead to `V` only. -/
def ClosedRates (R : RateMatrix q) (V : Set (State q)) : Prop := ∀ r y, Within V r → R.rate r y ≠ 0 → y ∈ V

theorem Trajectory.noisy {X : Type} {v : Neighbours X} {Q : Matrix q} {a : State q} {μ : Measure (History X q)}
    (h : Trajectory v Q a μ) : Noisy v Q a 0 μ :=
  (noisy_iff v Q a 0 μ).mpr (Gacs.Strong.table_rectangles (P := Q.toLib) (Q := Q.toLib) ((trajectory_iff v Q a μ).mp h)
    fun _ _ => (add_zero _).ge)

/-- The number of states. -/
def states (q : ℕ) : ℝ := Fintype.card (State q)
theorem states_pos : 0 < states q := by unfold states; exact_mod_cast Fintype.card_pos

section Slices
variable {R R' : RateMatrix q} {V : Set (State q)} {ε ρ δ : ℝ} (cl : ClosedRates R V) (near : NearRates R R' ε)
  (slow : ∀ r, R'.leave r ≤ ρ) (h : R'.Fine δ) {a : State q} {μ : Measure (History ℤ q)} (run : Trajectory line (R'.slice h) a μ)

include cl near run in
/-- An error in one cell and one step. -/
theorem error_le (ε0 : 0 < ε) (n : ℕ) (x : ℤ) : μ.real (leaves line V n x) ≤ δ*(states q*ε) := by
  have : IsProbabilityMeasure μ := run.1
  have k := run.noisy.step (past_univ n) x (outside V) (β := δ*(states q*ε)) fun r => by
    rw [add_zero,mass]
    have each : ∀ y ∈ outside V r, (R'.slice h).prob r y ≤ δ*ε := by
      intro y hy
      obtain ⟨i,o⟩ := mem_outside.mp hy
      have ne : y ≠ r.2.1 := fun e => o (e ▸ i.2.1)
      have z : R.rate r y = 0 := by
        by_contra p
        exact o (cl r y i p)
      have c := near r y
      rw [z,sub_zero] at c
      change (if y = r.2.1 then _ else _) ≤ _
      rw [ite_eq_right ne]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans c.le) h.1.le
    refine (Finset.sum_le_card_nsmul _ _ _ each).trans ?_
    rw [nsmul_eq_mul]
    have c : ((outside V r).card:ℝ) ≤ states q := by unfold states; exact_mod_cast Finset.card_le_univ _
    calc _ ≤ states q*(δ*ε) := mul_le_mul_of_nonneg_right c (mul_nonneg h.1.le ε0.le)
      _ = _ := by ring
  rw [probReal_univ,mul_one] at k
  have sub : leaves line V n x ⊆ Set.univ ∩ {w | w (n+1) x ∈ outside V (context line w n x)} :=
    fun w l => ⟨trivial,mem_outside.mpr l⟩
  exact (measureReal_mono sub (measure_ne_top _ _)).trans k

/-- Cell `x` changes its state in the step after time `n`. -/
def changes (n : ℕ) (x : ℤ) : Set (History ℤ q) := {w | w (n+1) x ≠ w n x}

include slow run in
theorem change_le {n : ℕ} {H : Set (History ℤ q)} (past : Past n H) (x : ℤ) : μ.real (H ∩ changes n x) ≤ δ*ρ*μ.real H := by
  have k := run.noisy.step past x (fun r => Finset.univ.erase r.2.1) (β := δ*ρ) fun r => by
    have e : mass (R'.slice h) r (Finset.univ.erase r.2.1) = δ*R'.leave r := by
      rw [mass,RateMatrix.leave,← Finset.sum_erase_add _ _ (Finset.mem_univ r.2.1),R'.center,add_zero,Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy => ite_eq_right (Finset.ne_of_mem_erase hy)
    rw [add_zero,e]
    exact mul_le_mul_of_nonneg_left (slow r) h.1.le
  refine le_trans (le_of_eq ?_) k
  congr 2
  ext w
  simp [changes,context,line]

/-- How a cell can get outside `V`. -/
theorem way_out {w : History ℤ q} {n : ℕ} {x : ℤ} (b : w (n+1) x ∉ V) (ok : w ∉ leaves line V n x) :
    w n x ∉ V ∨ (w ∈ changes n x ∧ (w n (x-1) ∉ V ∨ w n (x+1) ∉ V)) := by
  by_cases c : w n x ∈ V
  swap
  · exact .inl c
  refine .inr ⟨fun e => b (by rwa [e]),?_⟩
  by_contra no
  push Not at no
  exact ok ⟨⟨no.1,c,no.2⟩,b⟩

theorem past_out (n : ℕ) (x : ℤ) : Past n {w : History ℤ q | w n x ∉ V} :=
  ⟨show MeasurableSet ((fun w : History ℤ q => w n x) ⁻¹' Vᶜ) from
      (show Measurable fun w : History ℤ q => w n x by fun_prop) (Set.toFinite Vᶜ).measurableSet,
    fun w u e h => by change u n x ∉ V; rw [← e n le_rfl]; exact h⟩

theorem past_or {n : ℕ} {A B : Set (History ℤ q)} (a : Past n A) (b : Past n B) : Past n (A ∪ B) :=
  ⟨a.1.union b.1,fun w u e h => h.imp (a.2 w u e) (b.2 w u e)⟩

theorem past_mono {n k : ℕ} (l : n ≤ k) {A : Set (History ℤ q)} (a : Past n A) : Past k A :=
  ⟨a.1,fun w u e h => a.2 w u (fun m hm => e m (hm.trans l)) h⟩

include cl near slow run in
/-- **First bound**, for the time-sliced automaton. -/
theorem early_slice (ε0 : 0 < ε) (ρ0 : 0 ≤ ρ) (ha : a ∈ V) (n : ℕ) (x : ℤ) :
    μ.real {w | w n x ∉ V} ≤ states q*ε*(Real.exp ((2*ρ+1)*(n*δ))-1) := by
  have : IsProbabilityMeasure μ := run.1
  have K0 : 0 < states q*ε := mul_pos states_pos ε0
  have δ0 := h.1
  induction n generalizing x with
  | zero =>
    have z : μ {w | w 0 x ∉ V} = 0 := by
      refine measure_mono_null_ae (t := ∅) ?_ measure_empty
      filter_upwards [run.2.1] with w s b
      exact b (by rw [s]; exact ha)
    simp [measureReal_def,z]
  | succ n ih =>
    set G := Real.exp ((2*ρ+1)*(n*δ)) with hG
    have G1 : 1 ≤ G := Real.one_le_exp (by positivity)
    have sub : {w : History ℤ q | w (n+1) x ∉ V} ⊆ ({w | w n x ∉ V} ∪ leaves line V n x) ∪
        (({w | w n (x-1) ∉ V} ∪ {w | w n (x+1) ∉ V}) ∩ changes n x) := by
      intro w b
      by_cases l : w ∈ leaves line V n x
      · exact .inl (.inr l)
      rcases way_out b l with c|⟨c,e⟩
      · exact .inl (.inl c)
      · exact .inr ⟨e,c⟩
    have m := change_le slow h run (past_or (past_out (V := V) n (x-1)) (past_out (V := V) n (x+1))) x
    have two := measureReal_union_le (μ := μ) {w | w n (x-1) ∉ V} {w | w n (x+1) ∉ V}
    have step : μ.real {w | w (n+1) x ∉ V} ≤ states q*ε*(G-1) + δ*(states q*ε) + δ*ρ*(2*(states q*ε*(G-1))) := by
      refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add (ih x) (error_le cl near h run ε0 n x))) (m.trans ?_)))
      exact mul_le_mul_of_nonneg_left (by linarith [ih (x-1),ih (x+1)]) (mul_nonneg δ0.le ρ0)
    refine step.trans ?_
    have grow : 1+(2*ρ+1)*δ ≤ Real.exp ((2*ρ+1)*δ) := by linarith [Real.add_one_le_exp ((2*ρ+1)*δ)]
    have e : Real.exp ((2*ρ+1)*(((n+1:ℕ):ℝ)*δ)) = G*Real.exp ((2*ρ+1)*δ) := by
      rw [hG,← Real.exp_add]; congr 1; push_cast; ring
    rw [e]
    have k := mul_le_mul_of_nonneg_left grow (zero_le_one.trans G1)
    have g : G-1+δ+δ*ρ*(2*(G-1)) ≤ G*Real.exp ((2*ρ+1)*δ)-1 := by
      nlinarith [mul_nonneg δ0.le (sub_nonneg.mpr G1),mul_nonneg δ0.le ρ0]
    calc _ = states q*ε*(G-1+δ+δ*ρ*(2*(G-1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g K0.le

/-- The histories in which a wrong state can have come to the cell `y` from distance `L` of `x`. -/
def far (L : ℕ) (x : ℤ) : ℕ → ℤ → Set (History ℤ q)
  | 0, y => if (L:ℤ) < |y-x| then Set.univ else ∅
  | n+1, y => if (L:ℤ) < |y-x| then Set.univ else far L x n y ∪ ((far L x n (y-1) ∪ far L x n (y+1)) ∩ changes n y)

theorem past_changes (n : ℕ) (x : ℤ) : Past (n+1) (changes (q := q) n x) := by
  refine ⟨?_,fun w u e h => ?_⟩
  · exact (measurableSet_eq_fun ((measurable_pi_apply x).comp (measurable_pi_apply (n+1)))
      ((measurable_pi_apply x).comp (measurable_pi_apply n))).compl
  · change u (n+1) x ≠ u n x
    rw [← e (n+1) le_rfl,← e n n.le_succ]
    exact h

theorem past_far (L : ℕ) (x : ℤ) (n : ℕ) : ∀ y, Past n (far (q := q) L x n y) := by
  induction n with
  | zero =>
    intro y; rw [far]; split
    · exact past_univ 0
    · exact ⟨MeasurableSet.empty,fun _ _ _ h => h⟩
  | succ n ih =>
    intro y; rw [far]; split
    · exact past_univ _
    · refine past_or (past_mono n.le_succ (ih y)) ?_
      have a := past_mono n.le_succ (past_or (ih (y-1)) (ih (y+1)))
      have b := past_changes (q := q) n y
      exact ⟨a.1.inter b.1,fun w u e h => ⟨a.2 w u e h.1,b.2 w u e h.2⟩⟩

theorem far_of (L : ℕ) (x : ℤ) {w : History ℤ q} (start : ∀ y, w 0 y ∈ V) (n : ℕ)
    (ok : ∀ k < n, ∀ y, |y-x| ≤ (L:ℤ) → w ∉ leaves line V k y) : ∀ y, w n y ∉ V → w ∈ far L x n y := by
  induction n with
  | zero => exact fun y b => absurd (start y) b
  | succ n ih =>
    intro y b
    have ih := ih fun k hk => ok k (by omega)
    rw [far]; split
    · trivial
    · rename_i i
      rcases way_out b (ok n n.lt_succ_self y (not_lt.mp i)) with c|⟨c,e⟩
      · exact .inl (ih y c)
      · exact .inr ⟨e.imp (ih _) (ih _),c⟩

theorem exp_one_le : Real.exp 1 ≤ 4 := by
  have h : Real.exp (1/2) ≤ 2 := by
    have a := Real.add_one_le_exp (-(1/2:ℝ))
    have b : Real.exp (1/2) * Real.exp (-(1/2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1/2:ℝ)]
  calc Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := by rw [← Real.exp_add]; norm_num
    _ ≤ 2*2 := mul_le_mul h h (Real.exp_pos _).le (by norm_num)
    _ = 4 := by norm_num

include slow run in
theorem far_le (ρ0 : 0 ≤ ρ) (L : ℕ) (x : ℤ) (n : ℕ) :
    ∀ y, μ.real (far L x n y) ≤ Real.exp ((|y-x|:ℤ)-(L:ℝ)+8*ρ*(n*δ)) := by
  have : IsProbabilityMeasure μ := run.1
  have δ0 := h.1
  have out (n : ℕ) (y : ℤ) (i : (L:ℤ) < |y-x|) : (1:ℝ) ≤ Real.exp ((|y-x|:ℤ)-(L:ℝ)+8*ρ*(n*δ)) := by
    refine Real.one_le_exp ?_
    have : (L:ℝ) < ((|y-x|:ℤ):ℝ) := by exact_mod_cast i
    have : 0 ≤ 8*ρ*(n*δ) := by positivity
    linarith
  induction n with
  | zero =>
    intro y; rw [far]; split
    · rename_i i; rw [probReal_univ]; exact out 0 y i
    · rw [measureReal_empty]; exact (Real.exp_pos _).le
  | succ n ih =>
    intro y; rw [far]; split
    · rename_i i; rw [probReal_univ]; exact out (n+1) y i
    · set G := Real.exp ((|y-x|:ℤ)-(L:ℝ)+8*ρ*(n*δ)) with hG
      have G0 : 0 < G := Real.exp_pos _
      have side (z : ℤ) (hz : |z-x| ≤ |y-x|+1) : μ.real (far L x n z) ≤ 4*G := by
        refine (ih z).trans ?_
        have e : Real.exp ((|z-x|:ℤ)-(L:ℝ)+8*ρ*(n*δ)) ≤ Real.exp (1+((|y-x|:ℤ)-(L:ℝ)+8*ρ*(n*δ))) := by
          refine Real.exp_le_exp.mpr ?_
          have : ((|z-x|:ℤ):ℝ) ≤ ((|y-x|:ℤ):ℝ)+1 := by exact_mod_cast hz
          linarith
        rw [Real.exp_add 1,← hG] at e
        exact e.trans (mul_le_mul_of_nonneg_right exp_one_le G0.le)
      have a := side (y-1) (by have := abs_add_le (y-x) (-1); rw [show y-x+-1 = y-1-x by ring] at this; simpa using this)
      have b := side (y+1) (by have := abs_add_le (y-x) 1; rw [show y-x+1 = y+1-x by ring] at this; simpa using this)
      have m := change_le slow h run (past_or (past_far L x n (y-1)) (past_far L x n (y+1))) y
      have two := measureReal_union_le (μ := μ) (far L x n (y-1)) (far L x n (y+1))
      have e : Real.exp ((|y-x|:ℤ)-(L:ℝ)+8*ρ*(((n+1:ℕ):ℝ)*δ)) = G*Real.exp (8*ρ*δ) := by
        rw [hG,← Real.exp_add]; congr 1; push_cast; ring
      rw [e]
      have p := mul_nonneg δ0.le ρ0
      calc _ ≤ G + δ*ρ*(4*G+4*G) := (measureReal_union_le _ _).trans (add_le_add (ih y)
              (m.trans (mul_le_mul_of_nonneg_left (by linarith) p)))
        _ = G*(8*ρ*δ+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) G0.le

include cl near slow run in
/-- **Second bound**, for the time-sliced automaton. -/
theorem slowly_slice (ε0 : 0 < ε) (ρ0 : 0 ≤ ρ) (ha : a ∈ V) (L n : ℕ) (x : ℤ) :
    μ.real {w | w n x ∉ V} ≤ (2*L+1)*(n*δ)*(states q*ε) + Real.exp (8*ρ*(n*δ)-L) := by
  have : IsProbabilityMeasure μ := run.1
  let E : Set (History ℤ q) := ⋃ p ∈ Finset.range n ×ˢ Finset.Icc (x-L) (x+L), leaves line V p.1 p.2
  have sub : ∀ᵐ w ∂μ, w ∈ {w | w n x ∉ V} → w ∈ E ∪ far L x n x := by
    filter_upwards [run.2.1] with w s b
    by_cases e : w ∈ E
    · exact .inl e
    refine .inr (far_of L x (fun y => by rw [s]; exact ha) n (fun k hk y hy l => e ?_) x b)
    rw [abs_le] at hy
    exact Set.mem_iUnion₂.mpr ⟨(k,y),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk,Finset.mem_Icc.mpr (by dsimp only; omega)⟩,l⟩
  have e : μ.real E ≤ (2*L+1)*(n*δ)*(states q*ε) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
      error_le cl near h run ε0 _ _).trans (le_of_eq ?_))
    rw [nsmul_eq_mul,Finset.card_product,Finset.card_range,Int.card_Icc,show (x+L+1-(x-L)).toNat = 2*L+1 by omega]
    push_cast; ring
  have f := far_le slow h run ρ0 L x n x
  rw [sub_self,abs_zero,Int.cast_zero,show (0:ℝ)-L+8*ρ*(n*δ) = 8*ρ*(n*δ)-L by ring] at f
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans ((measureReal_union_le _ _).trans (add_le_add e f))
end Slices

/-- A bound for all fine slices holds for the process. -/
theorem Process.le {R : RateMatrix q} {a : State q} {ν : Measure (ℝ≥0 → ℤ → State q)} (h : Process R a ν) (A : Set (State q))
    (x : ℤ) (t : ℝ≥0) {b : ℝ} (all : ∀ δ (f : R.Fine δ) μ, Trajectory line (R.slice f) a μ →
      μ.real {w | w ⌊(t:ℝ)/δ⌋₊ x ∈ A} ≤ b) : ν.real {w | w t x ∈ A} ≤ b := by
  have : IsProbabilityMeasure ν := h.1
  obtain ⟨c,cp,small⟩ := Gacs.Paper.sufficiently_small R.toLib
  let δ : ℕ → ℝ := fun k => c / ((k:ℝ)+1)
  have fine (k : ℕ) : R.Fine (δ k) :=
    small _ (by positivity) (div_le_self cp.le (by have := k.cast_nonneg (α := ℝ); linarith))
  choose μ run using fun k => Gacs.Strong.runs_exists Gacs.Strong.line (R.slice (fine k)).toLib a
  have zero : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  let S : Finset (State q) := Finset.univ.filter (· ∈ A)
  have conv : Tendsto (fun k => (μ k).real {w | w ⌊(t:ℝ)/δ k⌋₊ x ∈ A}) atTop (𝓝 (ν.real {w | w t x ∈ A})) := by
    have l (k : ℕ) : (μ k).real {w | w ⌊(t:ℝ)/δ k⌋₊ x ∈ A} = ∑ y ∈ S, (μ k).real {w | w ⌊(t:ℝ)/δ k⌋₊ x = y} := by
      have : IsProbabilityMeasure (μ k) := (run k).1
      rw [← Gacs.Paper.Continuous.split (μ k) (g := fun w => w ⌊(t:ℝ)/δ k⌋₊ x) (by fun_prop) S]
      simp [S]
    have r : ν.real {w | w t x ∈ A} = ∑ y ∈ S, ν.real {w | w t x = y} := by
      rw [← Gacs.Paper.Continuous.split ν (g := fun w => w t x) (by fun_prop) S]
      simp [S]
    simp only [l,r]
    refine tendsto_finsetSum _ fun y _ => ?_
    simpa using h.2 {(t,x)} (fun _ => y) δ fine μ zero run
  exact le_of_tendsto' conv fun k => all (δ k) (fine k) (μ k) (run k)

theorem steps_le (t : ℝ≥0) {δ : ℝ} (h : 0 < δ) : (⌊(t:ℝ)/δ⌋₊:ℝ)*δ ≤ t :=
  (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) h.le).trans_eq (div_mul_cancel₀ _ h.ne')

section Process
variable {R R' : RateMatrix q} {V : Set (State q)} {ε ρ : ℝ} (cl : ClosedRates R V) (near : NearRates R R' ε)
  (slow : ∀ r, R'.leave r ≤ ρ) {a : State q} {ν : Measure (ℝ≥0 → ℤ → State q)} (h : Process R' a ν)
include cl near slow h

/-- **First bound.** -/
theorem early (ε0 : 0 < ε) (ρ0 : 0 ≤ ρ) (ha : a ∈ V) (x : ℤ) (t : ℝ≥0) :
    ν.real {w | w t x ∉ V} ≤ states q*Real.exp ((2*ρ+1)*t)*ε := by
  refine h.le Vᶜ x t fun δ f μ run => (early_slice cl near slow f run ε0 ρ0 ha _ x).trans ?_
  have e : Real.exp ((2*ρ+1)*(⌊(t:ℝ)/δ⌋₊*δ)) ≤ Real.exp ((2*ρ+1)*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (steps_le t f.1) (by positivity))
  calc _ ≤ states q*ε*Real.exp ((2*ρ+1)*t) := mul_le_mul_of_nonneg_left (by linarith) (mul_pos states_pos ε0).le
    _ = _ := by ring

/-- **Second bound.** -/
theorem slowly (ε0 : 0 < ε) (ρ0 : 0 ≤ ρ) (ha : a ∈ V) (L : ℕ) (x : ℤ) (t : ℝ≥0) :
    ν.real {w | w t x ∉ V} ≤ (2*L+1)*t*(states q*ε) + Real.exp (8*ρ*t-L) := by
  refine h.le Vᶜ x t fun δ f μ run => (slowly_slice cl near slow f run ε0 ρ0 ha L _ x).trans ?_
  have s := steps_le t f.1
  have K0 := (mul_pos (states_pos (q := q)) ε0).le
  refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s (by positivity)) K0) (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_left s (show 0 ≤ 8*ρ by positivity)]
end Process

end
end Memory
#print axioms Memory.early
#print axioms Memory.slowly
