module

public import Gacs.Paper.Lift21.Allocation

/-! D → C. Overlapping 10.16 cleanliness checks at adjacent sites are harmless when the large exceptions are added once per attempted contest. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Seven (Process Paths Region Budget allocated)
variable {q : ℕ} {P : Seven.Wide.Noise q} {V : Region}
    {B : Fin 4 → Process q} {U : Fin 4 → Paths q → Region}

def groupPrice := charge 4 + ∑ _j : Fin 4, extra

/-- Four complete workspace charges can be added to the discounted
bit price without changing the stall exponent used in C. -/
theorem group_price : groupPrice ≤ ENNReal.ofReal (63/64) := by
  have a : ENNReal.ofReal (1 - 1/2 * (1-9/16)^4) = charge 4 := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_sub _ (by norm_num),
      ENNReal.ofReal_one]
    rfl
  rw [groupPrice,← a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,extra,
    ← ENNReal.ofReal_nsmul,← ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Workspace exceptions need no disjointness within an attempt. -/
theorem extras (b : ∀ j, Budget P V extra (B j)) (a : ∀ j, allocated (B j) (U j))
    (I : Finset (Fin 4)) :
    Budget P V (∑ _j ∈ I, extra) (fun n w => ∑ j ∈ I, B j n w) ∧
      allocated (fun n w => ∑ j ∈ I, B j n w) (used I U) := by
  constructor
  · induction I using Finset.induction_on with
    | empty => simpa using Seven.constant_budget P V 0
    | @insert i I hi ih =>
      simpa only [Finset.sum_insert hi,Set.union_self] using Seven.combine (b i) ih
  · intro n w x y e
    exact Finset.sum_congr rfl fun j hj => a j n w x y (fun z l => e z ⟨j,hj,l⟩)

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ)
    {J : Fin 4 → Seven.Interval} (s : ∀ j, Pick b (J j))

/-- A whole attempt is funded on the union of its four full
windows. Within that attempt only the narrow primary observations
must be disjoint. The correction can only increase the floor. -/
theorem attempt_cost (h : Ready b.plan) (p : Funded u m) (d : Sources u m)
    (fits : ∀ j w, whereSpent (s j) w ⊆ V)
    (sep : ∀ w i j, i ≠ j → Disjoint (primary n (s i) w) (primary n (s j) w)) :
    ∃ D, Budget m.matrix V groupPrice D ∧
      allocated D (used Finset.univ (fun j => whereSpent (s j))) ∧
      (∀ k w, half ≤ D k w) ∧
      ∃ t : ℕ, ∀ k ≥ t, ∀ w, (∃ j, w ∈ selected m u n (s j)) → 1 ≤ D k w := by
  choose M R b₁ b₂ a₂ t pay using fun j => slot_funds m u n (s j) h p d (fits j)
  have v := discount_budget (I := Finset.univ) (K := M) (U := fun j => primary n (s j))
    (fun j _ => b₁ j) (fun w i _ j _ => sep w i j) (by simp)
  obtain ⟨z,f⟩ := extras b₂ a₂ Finset.univ
  have g := Seven.combine v z
  rw [Finset.card_univ,Fintype.card_fin,Set.union_self] at g
  refine ⟨_,g,?_,fun k w => (discount_floor _ _ k w).trans le_self_add,
    Finset.univ.sup t,?_⟩
  · intro k w r y e
    refine congrArg₂ (· + ·) (discount_alloc (U := fun j => primary n (s j))
      (fun j _ => (b₁ j).alloc) k w r y ?_) (f k w r y e)
    rintro x ⟨j,l,y⟩
    exact e _ ⟨j,l,y.1⟩
  · rintro k q w ⟨j,e⟩
    rcases pay j k ((Finset.le_sup (f := t) (Finset.mem_univ j)).trans q) w e with a|a
    · exact (discount_full (Finset.mem_univ j) a).ge.trans le_self_add
    · exact a.trans ((Finset.single_le_sum (f := fun j => R j k w)
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self)

end
end Gacs.Paper.Lift21
