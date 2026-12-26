module

public import Paper.Results

/-! # A wrong state needs an error in its light cone

Let `V` be a set of states which the unperturbed matrix never leaves: if a cell and its two neighbours are in `V`, then the
next state is in `V`. Start with a state of `V` in every cell. If a cell is outside `V` at time `n`, then somewhere in its
backward light cone a cell left `V` although its context was in `V`. Such a step has probability at most `ε`, and the cone
has `1 + 3 + ... + (2n-1) = n²` steps. -/

@[expose] public section

namespace Memory
open MeasureTheory
open scoped Classical
noncomputable section

variable {X : Type} {q d : ℕ}

/-- All three states of the context are in `V`. -/
def Within (V : Set (State q)) (r : Context q) : Prop := r.1 ∈ V ∧ r.2.1 ∈ V ∧ r.2.2 ∈ V

/-- From a context in `V` the matrix moves to `V` only. -/
def Closed (P : Matrix q) (V : Set (State q)) : Prop := ∀ r y, Within V r → P.prob r y ≠ 0 → y ∈ V

/-- One cell, one step, after any past event. -/
theorem Noisy.step {v : Neighbours X} {P : Matrix q} {a : State q} {ε : ℝ} {μ : Measure (History X q)}
    (h : Noisy v P a ε μ) {n : ℕ} {H : Set (History X q)} (past : Past n H) (x : X) (A : Context q → Finset (State q))
    {β : ℝ} (cap : ∀ r, mass P r (A r) + ε ≤ β) :
    μ.real (H ∩ {w | w (n+1) x ∈ A (context v w n x)}) ≤ β * μ.real H := by
  have : IsProbabilityMeasure μ := h.1
  have k := h.2.2 n {x} (fun _ => A) H past
  simp only [Finset.mem_singleton,forall_eq,Finset.prod_singleton] at k
  refine k.trans ?_
  have b : ∫ w in H, min 1 (mass P (context v w n x) (A (context v w n x)) + ε) ∂μ ≤ ∫ _ in H, β ∂μ := by
    by_cases i : IntegrableOn (fun w => min 1 (mass P (context v w n x) (A (context v w n x)) + ε)) H μ
    · exact setIntegral_mono i (integrableOn_const (measure_ne_top _ _)) fun w => (min_le_right _ _).trans (cap _)
    · rw [integral_undef i]
      by_cases p : 0 ≤ β
      · exact integral_nonneg fun _ => p
      · exfalso
        refine i ?_
        have m : Measurable fun w : History X q => context v w n x := by
          unfold context
          exact ((measurable_pi_apply _).comp (measurable_pi_apply n)).prodMk
            (((measurable_pi_apply _).comp (measurable_pi_apply n)).prodMk
              ((measurable_pi_apply _).comp (measurable_pi_apply n)))
        let f : Context q → ℝ := fun r => min 1 (mass P r (A r) + ε)
        have mf : Measurable f := measurable_of_finite f
        obtain ⟨M,hM⟩ : ∃ M, ∀ r, ‖f r‖ ≤ M := by
          obtain ⟨M,hM⟩ := (Set.finite_range fun r => ‖f r‖).bddAbove
          exact ⟨M,fun r => hM ⟨r,rfl⟩⟩
        exact (Measure.integrableOn_of_bounded (M := M) (measure_ne_top _ _) (mf.comp m).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => hM _))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at b
  exact b

/-- The whole space is an event of every past. -/
theorem past_univ (n : ℕ) : Past n (Set.univ : Set (History X q)) := ⟨MeasurableSet.univ,fun _ _ _ _ => trivial⟩

/-- Cell `x` leaves `V` in the step after time `n`, although its context was in `V`. -/
def leaves (v : Neighbours X) (V : Set (State q)) (n : ℕ) (x : X) : Set (History X q) :=
  {w | Within V (context v w n x) ∧ w (n+1) x ∉ V}

/-- The states outside `V`, tested only in contexts in `V`. -/
def outside (V : Set (State q)) (r : Context q) : Finset (State q) := if Within V r then Finset.univ.filter fun y => y ∉ V else ∅

theorem mem_outside {V : Set (State q)} {r : Context q} {y : State q} : y ∈ outside V r ↔ Within V r ∧ y ∉ V := by
  unfold outside; split <;> simp [*]

theorem leaves_le {v : Neighbours X} {P : Matrix q} {a : State q} {ε : ℝ} {μ : Measure (History X q)}
    (h : Noisy v P a ε μ) {V : Set (State q)} (cl : Closed P V) (n : ℕ) (x : X) : μ.real (leaves v V n x) ≤ ε := by
  have : IsProbabilityMeasure μ := h.1
  have k := h.step (past_univ n) x (outside V) (β := ε) fun r => by
    rw [mass,Finset.sum_eq_zero,zero_add]
    intro y hy
    obtain ⟨i,o⟩ := mem_outside.mp hy
    by_contra p
    exact o (cl r y i p)
  rw [probReal_univ,mul_one] at k
  have sub : leaves v V n x ⊆ Set.univ ∩ {w | w (n+1) x ∈ outside V (context v w n x)} :=
    fun w l => ⟨trivial,mem_outside.mpr l⟩
  exact (measureReal_mono sub (measure_ne_top _ _)).trans k

variable [Ring X]

/-- The neighbours at distance one: the line and the rings. -/
def nearest : Neighbours X := fun x => (x-1, x, x+1)

/-- Follow a wrong state back to an error in the light cone. -/
theorem trace {V : Set (State q)} {w : History X q} (start : ∀ x, w 0 x ∈ V) (n : ℕ) :
    ∀ x, w n x ∉ V → ∃ k < n, ∃ i ∈ Finset.Icc (-(k:ℤ)) k, w ∈ leaves nearest V (n-1-k) (x+(i:X)) := by
  induction n with
  | zero => exact fun x h => absurd (start x) h
  | succ n ih =>
    intro x h
    by_cases i : Within V (context nearest w n x)
    · exact ⟨0,n.succ_pos,0,by simp,by simpa [leaves] using ⟨i,h⟩⟩
    have : ∃ j ∈ Finset.Icc (-1:ℤ) 1, w n (x+(j:X)) ∉ V := by
      by_contra no
      push Not at no
      refine i ⟨?_,?_,?_⟩
      · simpa [context,nearest,sub_eq_add_neg] using no (-1) (by simp)
      · simpa [context,nearest] using no 0 (by simp)
      · simpa [context,nearest] using no 1 (by simp)
    obtain ⟨j,hj,b⟩ := this
    obtain ⟨k,hk,i,hi,l⟩ := ih _ b
    rw [Finset.mem_Icc] at hi hj
    refine ⟨k+1,by omega,j+i,Finset.mem_Icc.mpr (by push_cast; omega),?_⟩
    rw [show n+1-1-(k+1) = n-1-k by omega]
    push_cast
    rwa [← add_assoc]

theorem odd_sum (n : ℕ) : ∑ k ∈ Finset.range n, (2*(k:ℝ)+1) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

/-- **The cone bound.** -/
theorem cone {P : Matrix q} {a : State q} {ε : ℝ} {μ : Measure (History X q)} (h : Noisy nearest P a ε μ)
    {V : Set (State q)} (cl : Closed P V) (ha : a ∈ V) (n : ℕ) (x : X) :
    μ.real {w | w n x ∉ V} ≤ (n:ℝ)^2*ε := by
  have : IsProbabilityMeasure μ := h.1
  let E (k : ℕ) : Set (History X q) := ⋃ i ∈ Finset.Icc (-(k:ℤ)) k, leaves nearest V (n-1-k) (x+(i:X))
  have sub : ∀ᵐ w ∂μ, w ∈ {w | w n x ∉ V} → w ∈ ⋃ k ∈ Finset.range n, E k := by
    filter_upwards [h.2.1] with w s b
    obtain ⟨k,hk,i,hi,l⟩ := trace (fun x => by rw [s]; exact ha) n x b
    exact Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,Set.mem_iUnion₂.mpr ⟨i,hi,l⟩⟩
  have e (k : ℕ) : μ.real (E k) ≤ (2*(k:ℝ)+1)*ε := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => leaves_le h cl _ _).trans ?_)
    rw [nsmul_eq_mul,Int.card_Icc,show ((k:ℤ)+1- -(k:ℤ)).toNat = 2*k+1 by omega]
    push_cast; rfl
  calc _ ≤ μ.real (⋃ k ∈ Finset.range n, E k) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    _ ≤ ∑ k ∈ Finset.range n, μ.real (E k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (2*(k:ℝ)+1)*ε := Finset.sum_le_sum fun k _ => e k
    _ = _ := by rw [← Finset.sum_mul,odd_sum]

/-- On a ring with `N` cells the cone has at most `n N` steps. -/
theorem cone_ring {N : ℕ} [NeZero N] {P : Matrix q} {a : State q} {ε : ℝ} {μ : Measure (History (ZMod N) q)}
    (h : Noisy (ring N) P a ε μ) {V : Set (State q)} (cl : Closed P V) (ha : a ∈ V) (n : ℕ) (x : ZMod N) :
    μ.real {w | w n x ∉ V} ≤ (n:ℝ)*N*ε := by
  have : IsProbabilityMeasure μ := h.1
  have sub : ∀ᵐ w ∂μ, w ∈ {w | w n x ∉ V} → w ∈ ⋃ p ∈ Finset.range n ×ˢ (Finset.univ : Finset (ZMod N)), leaves (ring N) V p.1 p.2 := by
    filter_upwards [h.2.1] with w s b
    obtain ⟨k,hk,i,_,l⟩ := trace (fun x => by rw [s]; exact ha) n x b
    exact Set.mem_iUnion₂.mpr ⟨(n-1-k,x+(i:ZMod N)),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_univ _⟩,l⟩
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun p _ => leaves_le h cl _ _).trans (le_of_eq ?_)))
  rw [nsmul_eq_mul,Finset.card_product,Finset.card_range,Finset.card_univ,ZMod.card]
  push_cast; ring

end
end Memory
#print axioms Memory.cone
#print axioms Memory.cone_ring
