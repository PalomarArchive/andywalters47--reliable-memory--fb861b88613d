module

public import Gacs.Paper.S07.Activation

/-! Consumer E, §20.3 Randomize. Select
one future lower test. Each alternative
has the same budget, including branches
on which the colony fails to form. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven

variable {q : ℕ} {A : Seven.Wide.Noise q} {α : Type} {J : Interval}
    (S : Selector (filtration q) J α) {V : Region} {d : ℝ≥0∞}
    {tests : Condition α → Set (Paths q)}

/-- If all candidate events have a common
price, the event selected before its fresh
draws is paid on the containing window
with that same price, on every path. -/
theorem one_choice (funded : ∀ i, covers A (region i.2) (tests i) d)
    (fits : ∀ w, region (S.choose w).2 ⊆ V) :
    covers A V {w | w ∈ tests (S.choose w)} d := by
  choose F b h using funded
  have k := activate S d F (p := fun _ => d) b (fun _ => le_rfl) fits
  unfold pays at h
  choose N pay using h
  obtain ⟨m,up⟩ := (S.finite.image N).bddAbove
  refine ⟨_,k.1,max m (⌊J.hi⌋₊+1),?_⟩
  intro n z w a
  have y := max_le_iff.mp z
  have r : ready S n w := (S.lies w).2.trans_lt (Nat.lt_of_floor_lt y.2)
  rw [activated,ite_eq_left r]
  exact pay _ n ((up ⟨_,⟨w,rfl⟩,rfl⟩).trans y.1) w a

end
end Gacs.Paper.SelfOrg
