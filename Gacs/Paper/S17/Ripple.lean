module

public import Gacs.Paper.S14.Glue

/-! Lemma 17.2 part 4 supplies the intact member runs used in §20.
Heal-sync steps in the frozen shoulders. For a member at address a,
write H = 2·(lifted Age) + |a − Q/2|. Sibling heights differ by one.
We use H on the low side and −H on the high side, with index zero
against the fracture and index d held fixed. Allow an age step precisely
at a strict local minimum of the signed height. Each predicate reads
only the old nearest neighbours. This is the directed pair guard
amending 14.23. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

def slope (v : ℕ → ℤ) (d : ℕ) : Prop :=
  ∀ i, i < d → v (i+1) = v i + 1 ∨ v i = v (i+1) + 1

def fits (v : ℕ → ℤ) (i : ℕ) : Prop :=
  v i < v (i+1) ∧ (i = 0 ∨ v i < v (i-1))

def ripple (v : ℕ → ℤ) (d : ℕ) (serve : ℕ → Bool) (i : ℕ) : ℤ :=
  if i < d ∧ serve i = true ∧ fits v i then v i + 2 else v i

variable {v : ℕ → ℤ} {d i : ℕ} {serve : ℕ → Bool}

/-- A directed age correction preserves every previously joined edge,
including when either endpoint or both have a service opportunity. -/
theorem holds (h : slope v d) : slope (ripple v d serve) d := by
  intro i k
  have p := h i k
  unfold ripple
  simp only [fits,Nat.add_sub_cancel,Nat.add_eq_zero_iff,one_ne_zero,and_false,false_or]
  split_ifs <;> omega

/-- No correction crosses the outer frozen cell. Each update is either
a hold or one step in the agreed direction. -/
theorem bound (v : ℕ → ℤ) (d : ℕ) (serve : ℕ → Bool) (i : ℕ) :
    v i ≤ ripple v d serve i ∧ ripple v d serve i ≤ v i + 2 ∧
    (d ≤ i → ripple v d serve i = v i) := by
  unfold ripple
  split <;> omega

/-- At the lowest remaining signed height, provided that the fixed
far end leaves room, every serviced site must move. -/
theorem level_step (h : slope v d) (a b : ℤ)
    (ready : ∀ j, j ≤ d → min a (b - j) ≤ v j)
    (m : i < d) (c : a < b - i) (z : v i ≤ a) (u : serve i = true) :
    ripple v d serve i = v i + 2 := by
  have s := ready (i+1) m
  have e := h i m
  have j : i = 0 ∨ v i < v (i-1) := by
    by_cases g : i = 0
    · exact Or.inl g
    have p := ready (i-1) (by omega)
    have l := h (i-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at l
    omega
  exact ite_eq_left ⟨m,u,by unfold fits; omega⟩

/-- A legal shoulder has no site more than its length below
the held outer value. -/
theorem floor_height (h : slope v d) (m : i ≤ d) : v d - d ≤ v i := by
  suffices v d ≤ v i + (d:ℤ) - i by omega
  induction d, m using Nat.le_induction with
  | base => omega
  | succ n k ih =>
    have p := h n (by omega)
    have q := ih (fun j l => h j (by omega))
    omega

end
end Gacs.Paper.Seventeen
