module

public import Gacs.Adaptive.Product
public import Mathlib.Tactic.NormNum

/-! A small family of adverse choices. Even controls on each outcome
alone may be misleading. A certificate specifies what information was
used to make each change. For adaptively disjoint changes we can hedge
the union of the adverse events by a multi-affine function. -/

@[expose] public section

namespace Gacs.Adaptive
open Strong
noncomputable section

variable {q N : ℕ} {P : Table q} {F G : Capital q}

def trunc (F : Capital q) : Capital q := fun h => min 1 (F h)

structure UnitFair (P : Table q) (N : ℕ) (F : Capital q) : Prop extends Fair P N F where
  bound : ∀ h, F h ≤ 1

/-- Capping a nonnegative fair reserve at one preserves both its
local inequality and its ability to cover an indicator. -/
theorem cap (fair : Fair P N F) : UnitFair P N (trunc F) := by
  refine ⟨⟨fun h => le_min zero_le_one (fair.nonneg h),?_⟩,fun _ => min_le_left _ _⟩
  intro h t r
  apply le_min
  · calc
      _ ≤ ∑ b, P.entry r b * 1 := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (min_le_left _ _) (P.range r b).1
      _ = 1 := by simp [P.total]
  · exact (Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (min_le_right _ _) (P.range r b).1).trans (fair.localBound h t r)

def eitherPrice (F G : Capital q) : Capital q := fun h => F h + (1 - F h) * G h

/-- Combining two capped reserves uses a price affine in each argument.
Only the active argument can change at a reveal. No independence across
whole tests is presumed. -/
theorem either_fair (f : UnitFair P N F) (g : UnitFair P N G)
    (dis : ∀ h : History q, h.length < N →
      (∀ b, F (b::h) = F h) ∨ (∀ b, G (b::h) = G h)) :
    UnitFair P N (eitherPrice F G) := by
  have comp (h : History q) :
      eitherPrice F G h = 1 - (1 - F h) * (1 - G h) := by unfold eitherPrice; ring
  have swap (h : History q) : eitherPrice F G h = G h + (1 - G h) * F h := by
    unfold eitherPrice
    ring
  refine ⟨⟨fun h => add_nonneg (f.nonneg h)
    (mul_nonneg (sub_nonneg.mpr (f.bound h)) (g.nonneg h)),?_⟩,fun h => ?_⟩
  · intro h t r
    rcases dis h t with lf | rg
    · simp only [eitherPrice,lf,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,P.total,one_mul]
      apply add_le_add le_rfl
      simp_rw [mul_left_comm (P.entry r _) (1 - F h), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (g.localBound h t r) (sub_nonneg.mpr (f.bound h))
    · simp only [swap,rg,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,P.total,one_mul]
      apply add_le_add le_rfl
      simp_rw [mul_left_comm (P.entry r _) (1 - G h), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (f.localBound h t r) (sub_nonneg.mpr (g.bound h))
  · rw [comp]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (f.bound h)) (sub_nonneg.mpr (g.bound h)))

variable {I : Type} {S : Finset I} {K : I → Capital q} {U : I → History q → Prop}

def anyPrice (S : Finset I) (K : I → Capital q) : Capital q := fun h =>
  1 - ∏ i ∈ S, (1 - trunc (K i) h)

/-- Simultaneous coverage of a union of bad events under disjoint
adaptive use of elementary letters. Each reserve can itself be a sum
or product representing a coarser event. -/
theorem any_fair (f : ∀ i ∈ S, Fair P N (K i))
    (use : ∀ i ∈ S, Uses N (K i) (U i))
    (dis : ∀ h : History q, h.length < N → ∀ i ∈ S, ∀ j ∈ S, U i h → U j h → i = j) :
    UnitFair P N (anyPrice S K) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show anyPrice ∅ K = (fun _ => 0) by funext h; simp [anyPrice]]
    exact ⟨fixed le_rfl,fun _ => zero_le_one⟩
  | @insert i s hi ih =>
    have eq : anyPrice (insert i s) K = eitherPrice (trunc (K i)) (anyPrice s K) := by
      funext h
      rw [eitherPrice,anyPrice,anyPrice,Finset.prod_insert hi]
      ring
    rw [eq]
    apply either_fair (cap (f i (by simp)))
    · exact ih (fun j hj => f j (by simp [hj])) (fun j hj => use j (by simp [hj]))
        (fun h t k hk j hj => dis h t k (by simp [hk]) j (by simp [hj]))
    intro h t
    by_cases ui : U i h
    · right
      intro b
      unfold anyPrice
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have uj : ¬U j h := fun a => hi ((dis h t i (by simp) j (by simp [hj]) ui a).symm ▸ hj)
      simp only [trunc,use j (by simp [hj]) h t uj]
    · left
      intro b
      simp only [trunc,use i (by simp) h t ui]

/-- If any component covers a failure, the combined reserve is one. -/
theorem any_paid {h : History q} (bad : ∃ i ∈ S, 1 ≤ K i h) : anyPrice S K h = 1 := by
  obtain ⟨i,hi,paid⟩ := bad
  have z : 1 - trunc (K i) h = 0 := by simp [trunc,min_eq_left paid]
  rw [anyPrice,Finset.prod_eq_zero hi z,sub_zero]

/-- Four or fewer adverse coin tests each priced at most 9/16 cost
strictly less than 31/32 in total under the disjoint allocation above.
The number four matters. The fifth power would lose the strict bound
at the fair coin, and even the weak bound with any positive bias. -/
theorem four (size : S.card ≤ 4) (each : ∀ i ∈ S, K i [] ≤ 9/16) :
    anyPrice S K [] < 31/32 := by
  have b : (7/16:ℝ)^4 ≤ ∏ i ∈ S, (1 - trunc (K i) []) := by
    calc
      _ ≤ (7/16:ℝ)^S.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) size
      _ = ∏ _i ∈ S, (7/16:ℝ) := by rw [Finset.prod_const]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i hi => by
        have le : trunc (K i) [] ≤ 9/16 := (min_le_right _ _).trans (each i hi)
        linarith)
  unfold anyPrice
  linarith

end
end Gacs.Adaptive
