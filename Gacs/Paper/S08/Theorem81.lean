module

public import Gacs.Paper.S08.Effective

/-! Theorem 8.1. The auxiliary data are exactly Prev and Age.
The arbitrary zero of the auxiliary alphabet consists of the
given zero letter and clock zero. -/

@[expose] public section

namespace Gacs.Paper.Eight

open scoped Classical
noncomputable section

variable {S : Type} {U : ℕ} (Tr : Transition S) (ξ : Config ℤ S) (z : S)

/-- Synchronous evolution from the prescribed seed has constant
age across each row. Every site is free at each such row. -/
theorem synchronous (size : 2 < U) (n : ℕ) :
    evolve (march Tr U) (seed U ξ z) n = profile Tr U ξ z (fun _ => n) ∧
    ∀ x, x ∈ free (march Tr U) (evolve (march Tr U) (seed U ξ z) n) := by
  induction n with
  | zero =>
    have a : close (fun _ => 0) := fun _ _ _ => Nat.zero_le _
    rw [evolve,← start_profile Tr U ξ z]
    exact ⟨rfl,fun x => (profile_free Tr ξ z size a x).mpr ⟨le_rfl,le_rfl⟩⟩
  | succ n ih =>
    have a (n : ℕ) : close (fun _ => n) := fun _ _ _ => Nat.le_succ _
    have e : evolve (march Tr U) (seed U ξ z) (n+1) =
        profile Tr U ξ z (fun _ => n+1) := by
      rw [evolve,ih.1]
      funext x
      exact profile_advance Tr ξ z size (a n)
        ((profile_free Tr ξ z size (a n) x).mpr ⟨le_rfl,le_rfl⟩)
    rw [e]
    exact ⟨rfl,fun x => (profile_free Tr ξ z size (a (n+1)) x).mpr ⟨le_rfl,le_rfl⟩⟩

def simulates {R : Type} (Tr : Transition S) (zero : R) (T : Transition (S × R)) :=
  ∀ (ξ₂ : Config ℤ S) (ξ₁ : Config ℤ (S × R)), (∀ x, (ξ₁ x).1 = ξ₂ x) →
    (∀ x, (ξ₁ x).2 = zero) → ∀ η, trajectory T η → atTime η 0 = ξ₁ →
      trajectory Tr (fun x t => (η x t).1) ∧
      ∀ x (n : ℕ), η x (n+1) ≠ η x n

/-- On held real-time histories the Cur field simulates the
input rule, and the whole state changes at each grid update. -/
theorem projects (size : 2 < U) :
    simulates Tr (z,(0 : ZMod U)) (march Tr U) := by
  intro ξ₂ ξ₁ current aux η run start
  have eq : ξ₁ = seed U ξ₂ z := funext fun x => Prod.ext (current x) (aux x)
  have path := (unique_trajectory (march Tr U) ξ₁).unique ⟨start,run⟩
    (show atTime (hold (evolve (march Tr U) ξ₁)) 0 = ξ₁ ∧
      trajectory (march Tr U) (hold (evolve (march Tr U) ξ₁)) from
        ⟨by funext x; simp [atTime,hold,evolve],evolve_trajectory _ _⟩)
  rw [eq] at path
  subst η
  constructor
  · have p : (fun x t => (hold (evolve (march Tr U) (seed U ξ₂ z)) x t).1) =
        hold (evolve Tr ξ₂) := by
      funext x t
      simp only [hold,(synchronous Tr ξ₂ z size _).1,profile,record]
    rw [p]
    exact evolve_trajectory _ _
  · intro x n
    rw [← Nat.cast_succ,hold,hold,Nat.floor_natCast,Nat.floor_natCast,evolve]
    exact (synchronous Tr ξ₂ z size n).2 x

/-- Theorem 8.1, for an arbitrary finite input alphabet with
a chosen zero. The simulator has the stated product form with
finite auxiliary alphabet. Its updates commute on every row. -/
theorem theorem81 [Finite S] [Nonempty S] :
    ∃ R : Type, Finite R ∧ ∃ (zero : R) (T : Transition (S × R)),
      commutative T ∧ simulates Tr zero T := by
  let z : S := Classical.arbitrary S
  exact ⟨S × ZMod 3,inferInstance,⟨z,0⟩,march Tr 3,
    march_commutes Tr (by decide) ⟨1,rfl⟩,projects Tr z (by decide)⟩

end
end Gacs.Paper.Eight
