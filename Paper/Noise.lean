module

public import Paper.Results

/-! # The noise of the theorems and the noise of the text

Three facts about `Noisy`, stated for the definitions of `Paper/Statements.lean`. For a deterministic rule the class is
exactly the one of Definition 2.19 of Gács. Noise which uses hidden information is included. On a ring the memory lasts for
a time exponential in `h₀`. -/

@[expose] public section

namespace Memory
open MeasureTheory
open scoped Classical
noncomputable section

variable {X : Type} {q d : ℕ} {v : Neighbours X} {a : State q} {ε : ℝ} {μ : Measure (History X q)}

/-- A deterministic rule as a matrix: probability 1 on its value. -/
def sure (f : Context q → State q) : Matrix q where
  prob r y := if y = f r then 1 else 0
  range r y := by split_ifs <;> norm_num
  total r := by simp

theorem sure_mass (f : Context q → State q) (r : Context q) (B : Finset (State q)) :
    mass (sure f) r B = if f r ∈ B then 1 else 0 := by simp [mass,sure]

/-- Definition 2.19 (p. 19): after any past event, the probability that `k` given cells all break the rule at the next
step is at most `ε^k`. -/
def Perturbed (v : Neighbours X) (f : Context q → State q) (a : State q) (ε : ℝ) (μ : Measure (History X q)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, w 0 = fun _ => a) ∧
  ∀ n (S : Finset X) H, Past n H →
    μ.real (H ∩ {w | ∀ x ∈ S, w (n+1) x ≠ f (context v w n x)}) ≤ ε^S.card * μ.real H

/-- For a deterministic rule the noisy histories are exactly the trajectories of Definition 2.19. -/
theorem noisy_iff_perturbed (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (f : Context q → State q) :
    Noisy v (sure f) a ε μ ↔ Perturbed v f a ε μ := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,fun n S H p => ?_⟩
    have := h.1
    have k := h.2.2 n S (fun _ r => Finset.univ.filter (· ≠ f r)) H p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at k
    refine k.trans (le_of_eq ?_)
    have c (w : History X q) : ∏ x ∈ S, min 1 (mass (sure f) (context v w n x)
        (Finset.univ.filter (· ≠ f (context v w n x))) + ε) = ε^S.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [sure_mass,e1]
    simp only [c,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    ring
  · intro h
    have := h.1
    refine Gacs.Strong.build_rectangles v (sure f).toLib a ε h.2.1 fun n S A H p z fix => ?_
    let S' := S.filter fun i => f (z i) ∉ A i (z i)
    have sub : H ∩ Gacs.Strong.box v n S A ⊆ H ∩ {w | ∀ i ∈ S', w (n+1) i ≠ f (context v w n i)} := by
      rintro w ⟨hw,b⟩
      refine ⟨hw,fun i hi bad => ?_⟩
      have hi := Finset.mem_filter.mp hi
      have k := b i hi.1
      rw [bad] at k
      have e : context v w n i = z i := fix w hw i hi.1
      rw [show Gacs.Strong.localRow v w n i = z i from e,e] at k
      exact hi.2 k
    refine (measureReal_mono sub).trans ((h.2.2 n S' H p).trans (le_of_eq ?_))
    rw [mul_comm]
    congr 1
    rw [← Finset.prod_const,Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    have m0 : Gacs.Strong.price (sure f).toLib ε A i (z i) = min 1 ((if f (z i) ∈ A i (z i) then 1 else 0) + ε) := by
      rw [← sure_mass]; rfl
    rw [m0]
    by_cases m : f (z i) ∈ A i (z i)
    · simp [m,e0]
    · simp [m,e1]

/-- Noise which depends on hidden information (further coins, an adversary's memory) is included. Here `G n` is all that
the adversary knows at time `n`, and only the visible history is kept in the end. -/
theorem noisy_of_hidden [Countable X] {Ω : Type} [m : MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {P : Matrix q} {w : Ω → History X q} (mw : Measurable w) (G : ℕ → MeasurableSpace Ω)
    (known : ∀ n H, Past n H → MeasurableSet[G n] (w ⁻¹' H))
    (start : ∀ᵐ o ∂ρ, w o 0 = fun _ => a)
    (h : ∀ n (S : Finset X) (A : X → Context q → Finset (State q)) K, MeasurableSet[G n] K →
      ρ.real (K ∩ {o | ∀ x ∈ S, w o (n+1) x ∈ A x (context v (w o) n x)}) ≤
        ∫ o in K, ∏ x ∈ S, min 1 (mass P (context v (w o) n x) (A x (context v (w o) n x)) + ε) ∂ρ) :
    Noisy v P a ε (ρ.map w) := by
  refine ⟨⟨by rw [Measure.map_apply mw .univ]; simp⟩,?_,fun n S A H p => ?_⟩
  · refine (ae_map_iff mw.aemeasurable ?_).mpr start
    exact measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  · have bm : MeasurableSet {w : History X q | ∀ x ∈ S, w (n+1) x ∈ A x (context v w n x)} :=
      Gacs.Strong.box_meas v n S A
    rw [map_measureReal_apply mw (p.1.inter bm),Set.preimage_inter]
    refine (h n S A _ (known n H p)).trans (le_of_eq ?_)
    rw [setIntegral_map p.1 ?_ mw.aemeasurable]
    refine (Finset.measurable_prod _ fun i _ => ?_).aestronglyMeasurable
    exact (measurable_of_finite (Gacs.Strong.price P.toLib ε A i)).comp (Gacs.Strong.read_local v n i)

/-- "The memory lasts for a time exponential in `h₀(N,c₂)`" (p. 21): up to the time `ε^(1-h₀(N,c₂))` the error on a ring of
`N` cells is of the order of `ε`, apart from the terms of the start. -/
theorem ring_memory (c : ℝ) (hc : 1 < c) :
    ∃ (q d : ℕ) (P : Matrix q) (F : Field q d) (C δ c₂ : ℝ) (N₀ : ℕ), 0 < δ ∧ 1 < c₂ ∧
    ∀ s : State d, ∃ a : State q, read F a = s ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ N, N₀ ≤ N →
    ∀ μ, Noisy (ring N) P a ε μ → ∀ (x : ZMod N) (n : ℕ), 0 < n → (n:ℝ) ≤ ε^(1 - h₀ N c₂) →
      μ.real {w | read F (w n x) ≠ s} < (n:ℝ)^(-c) + C*(N:ℝ)^(-c) + 2*C*ε := by
  obtain ⟨q,d,P,F,C,δ,c₂,N₀,Cp,δp,_,hc₂,_,k⟩ := theoremB c hc
  refine ⟨q,d,P,F,C,δ,c₂,N₀,δp,hc₂,fun s => ?_⟩
  obtain ⟨a,r,z⟩ := k s
  refine ⟨a,r,fun ε e small N hN μ m x n tp short => ?_⟩
  have b := (z ε e small).2 N hN μ m x n tp
  have p : (n:ℝ)*ε^h₀ N c₂ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right short (Real.rpow_nonneg e.le _)).trans (le_of_eq ?_)
    rw [← Real.rpow_add e]; simp
  have := mul_le_mul_of_nonneg_left p Cp.le
  rw [mul_assoc C (n:ℝ)] at b
  linarith

end
end Memory
