module

public import Gacs.StrongStatement
public import Mathlib.Tactic.Linarith

/-! A proposed replacement for the use of (7.11), restricted to finite
causal observations in the discrete model. A capital at each history is
known before the next letter. A later decision may stop a test without
reducing its initial price retrospectively. The probability theorem in
Reveals uses the actual history law of StrongStatement. -/

@[expose] public section

namespace Gacs.Adaptive
open Strong
noncomputable section

abbrev History (q : ℕ) := List (Word q)
abbrev Capital (q : ℕ) := History q → ℝ

variable {q N : ℕ} {P : Table q} {F G : Capital q}

/-- No expected increase at an elementary reveal, for every possible
input triple. The most recent observations come first. -/
structure Fair (P : Table q) (N : ℕ) (F : Capital q) : Prop where
  nonneg : ∀ h, 0 ≤ F h
  localBound : ∀ h : History q, h.length < N → ∀ r : Triple q,
    ∑ b, P.entry r b * F (b :: h) ≤ F h

/-- A budget may be allocated at a prefix according to the whole
history. Outside the chosen uses it cannot depend on the next letter. -/
def Uses (N : ℕ) (F : Capital q) (active : History q → Prop) :=
  ∀ h : History q, h.length < N → ¬active h → ∀ b, F (b::h) = F h

/-- A fixed reserve cannot grow in expectation. -/
theorem fixed {c : ℝ} (hc : 0 ≤ c) : Fair P N (fun _ => c) := by
  exact ⟨fun _ => hc,fun _ _ r => by rw [← Finset.sum_mul,P.total,one_mul]⟩

/-- Initial reserves for alternative witnesses add, even if the tests
overlap. The theorem does not infer a smaller price from hindsight. -/
theorem plus (f : Fair P N F) (g : Fair P N G) :
    Fair P N (fun h => F h + G h) := by
  refine ⟨fun h => add_nonneg (f.nonneg _) (g.nonneg _),fun h t r => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (f.localBound h t r) (g.localBound h t r)

/-- Two tests with adaptively disjoint changes can be multiplied even
when their turns interleave. At a given history the inactive test is
constant over all choices of the next letter. -/
theorem times (f : Fair P N F) (g : Fair P N G)
    (dis : ∀ h : History q, h.length < N →
      (∀ b, F (b::h) = F h) ∨ (∀ b, G (b::h) = G h)) :
    Fair P N (fun h => F h * G h) := by
  refine ⟨fun h => mul_nonneg (f.nonneg _) (g.nonneg _),fun h t r => ?_⟩
  rcases dis h t with lf | rg
  · simp_rw [lf, ← mul_assoc, mul_comm _ (F h), mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (g.localBound h t r) (f.nonneg h)
  · simp_rw [rg, ← mul_assoc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (f.localBound h t r) (g.nonneg h)

variable {I : Type} {S : Finset I} {K : I → Capital q}
  {U : I → History q → Prop}

/-- Every term keeps its preassigned price in a finite union. -/
theorem alternatives (fair : ∀ i ∈ S, Fair P N (K i)) :
    Fair P N (fun h => ∑ i ∈ S, K i h) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fixed le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact plus (fair i (by simp)) (ih fun j hj => fair _ (by simp [hj]))

/-- Any finite family of disjoint certificates combines at the product
price. Different histories may allocate the next letter differently. -/
theorem simultaneous (fair : ∀ i ∈ S, Fair P N (K i))
    (uses : ∀ i ∈ S, Uses N (K i) (U i))
    (dis : ∀ h : History q, h.length < N →
      ∀ i ∈ S, ∀ j ∈ S, U i h → U j h → i = j) :
    Fair P N (fun h => ∏ i ∈ S, K i h) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact fixed zero_le_one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    apply times (fair i (by simp))
    · exact ih (fun j hj => fair j (by simp [hj])) (fun j hj => uses j (by simp [hj]))
        (fun h t k hk j hj => dis h t k (by simp [hk]) j (by simp [hj]))
    intro h t
    by_cases ui : U i h
    · right
      intro b
      refine Finset.prod_congr rfl fun j hj => uses j (by simp [hj]) h t (fun uj => ?_) b
      exact hi ((dis h t i (by simp) j (by simp [hj]) ui uj).symm ▸ hj)
    · exact Or.inl (uses i (by simp) h t ui)

/-- Inactive subtests make the whole sum of products inactive.
This is the locality needed to use a compiled certificate at the next level. -/
theorem enclosed {J : Type} (T : I → Finset J) (L : I → J → Capital q)
    (W : History q → Prop) (sub : ∀ i ∈ S, ∀ j ∈ T i, Uses N (L i j) W) :
    Uses N (fun h => ∑ i ∈ S, ∏ j ∈ T i, L i j h) W := by
  intro h t no b
  exact Finset.sum_congr rfl fun i hi => Finset.prod_congr rfl fun j hj =>
    sub i hi j hj h t no b

end
end Gacs.Adaptive
