module

public import Gacs.Paper.S11.StartupGoal

/-! #4867. A deleted point has a containing island wholly disjoint from
the startup band. Every linked damaged neighbor belongs to that same
island. This holds for arbitrary sets, even when the link crosses a band
endpoint. Ordinary survivors and band hits always survive. -/

@[expose] public section

namespace Gacs.Paper.Ten

theorem linkedDeletion : LinkedDeletion := by
  intro s t D p q old cut near survives
  apply cut
  refine ⟨old,fun A island away member => survives.2 A island away ?_⟩
  exact (far_iff ..).mp island.2.2 _ member _ survives.1 near

variable {s t : Size} {D : Marks} {p : Point}

theorem lift_boot (h : p ∈ lift s t D) : p ∈ boot s t D :=
  ⟨h.1,fun A i _ => h.2 A i⟩

theorem band_boot (h : p ∈ D) (b : band s t p) : p ∈ boot s t D :=
  ⟨h,fun _ _ away mem => away p mem b⟩

theorem removed_island (h : p ∈ D) (cut : p ∉ boot s t D) :
    ∃ A, Island s t D A ∧ p ∈ A := by
  have miss : ¬ ∀ A, Island s t D A → p ∉ A := fun a => cut (lift_boot ⟨h,a⟩)
  push Not at miss
  exact miss

end Gacs.Paper.Ten
