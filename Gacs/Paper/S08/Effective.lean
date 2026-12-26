module

public import Gacs.Paper.S08.Profiles

/-! Invariant histories for the marching soldiers started as on
p. 77. Simultaneous updates may be arbitrary subsets of free
sites. No assumption is made that any given site ever advances. -/

@[expose] public section

namespace Gacs.Paper.Eight

open scoped Classical
noncomputable section

variable {S : Type} {U : ℕ} {Tr : Transition S} {ξ : Config ℤ S} {z : S}
    {η : Rows ℤ (Cell S U)}

def ages (η : Rows ℤ S) (k : ℕ) := fun x => effective η x k

/-- The effective age of every cell is nondecreasing. -/
theorem age_step (η : Rows ℤ S) (k : ℕ) (x : ℤ) : ages η k x ≤ ages η (k+1) x := by
  simp [ages,effective]

/-- At each date the state records exactly the current
and previous values for each effective age, and adjacent
effective ages differ by at most one. This is Figure 6. -/
theorem profile_at (size : 2 < U) (run : ACA (march Tr U) η) (start : η 0 = seed U ξ z)
    (k : ℕ) : close (ages η k) ∧ η k = profile Tr U ξ z (ages η k) := by
  induction k with
  | zero =>
    change close (fun _ => 0) ∧ η 0 = profile Tr U ξ z (fun _ => 0)
    exact ⟨fun _ _ _ => Nat.zero_le _, start.trans (start_profile Tr U ξ z).symm⟩
  | succ k ih =>
    obtain ⟨adj,states⟩ := ih
    have move (x) (e : η (k+1) x ≠ η k x) :
        x ∈ free (march Tr U) (profile Tr U ξ z (ages η k)) := by
      rw [← states]
      exact updates_free run k e
    constructor
    · intro x y linked
      have past := age_step η k y
      by_cases changed : η (k+1) x = η k x
      · have eq : ages η (k+1) x = ages η k x := by
          rw [ages,effective_step,ite_eq_left changed]; rfl
        exact eq.le.trans ((adj x y linked).trans (Nat.succ_le_succ past))
      · have c := (profile_ahead Tr ξ z size adj linked).mp
          (neighbor_ready size (move x changed) linked)
        rw [ages,effective_step,ite_eq_right changed]
        exact Nat.succ_le_succ (c.trans past)
    · funext x
      change η (k+1) x = record Tr U ξ z x (effective η x (k+1))
      rw [effective_step]
      split
      · rename_i h
        exact h.trans (congrFun states x)
      · rename_i h
        exact ((run x k).resolve_left h).trans
          ((congrArg (fun r => nextRow (march Tr U) r x) states).trans
            (profile_advance Tr ξ z size adj (move x h)))

/-- For an aligned initialization the marching rule has
invariant histories in the exact sense of Definition 8.6.
The witness includes the auxiliary fields. -/
theorem invariant_seed (Tr : Transition S) (size : 2 < U) (ξ : Config ℤ S) (z : S) :
    invariant (march Tr U) (seed U ξ z) :=
  ⟨record Tr U ξ z,fun _ run start x k => congrFun (profile_at size run start k).2 x⟩

/-- The Cur projection of every asynchronous trajectory equals
the original trajectory at the local effective age, even when
the update sets cause unbounded delays. -/
theorem effective_cur (size : 2 < U) (run : ACA (march Tr U) η)
    (start : η 0 = seed U ξ z) (x : ℤ) (k : ℕ) :
    Cur (η k x) = evolve Tr ξ (effective η x k) x :=
  congrArg Cur (congrFun (profile_at size run start k).2 x)

end
end Gacs.Paper.Eight
