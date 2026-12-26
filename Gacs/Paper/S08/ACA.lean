module

public import Gacs.Paper.S02.Deterministic

/-! Definitions 8.1–8.8 on the infinite integer line.
The update set records only actual changes. -/

@[expose] public section

namespace Gacs.Paper.Eight

open scoped Classical
noncomputable section

variable {S : Type} (Tr : Transition S)

def ACA (η : Rows ℤ S) := ∀ x t, η (t+1) x = η t x ∨ η (t+1) x = nextRow Tr (η t) x
def free (ξ : Config ℤ S) := {x | nextRow Tr ξ x ≠ ξ x}
def step (ξ : Config ℤ S) (E : Set ℤ) : Config ℤ S :=
  fun x => if x ∈ E then nextRow Tr ξ x else ξ x
def updates (η : Rows ℤ S) (t : ℕ) := {x | η (t+1) x ≠ η t x}

def indicator (x : ℤ) (E : Set ℤ) : ℕ := if x ∈ E then 1 else 0

def effective (η : Rows ℤ S) (x : ℤ) : ℕ → ℕ
  | 0 => 0
  | t+1 => effective η x t + indicator x (updates η t)

def invariant (ξ : Config ℤ S) :=
  ∃ ζ : ℤ → ℕ → S, ∀ η, ACA Tr η → η 0 = ξ → ∀ x t, η t x = ζ x (effective η x t)

def twice (ξ : Config ℤ S) (E F : Set ℤ) := step Tr (step Tr ξ E) F

def commutative := ∀ ξ, ∀ x ∈ free Tr ξ, ∀ y ∈ free Tr ξ,
  x ≠ y → twice Tr ξ {x} {y} = twice Tr ξ {y} {x}

variable {Tr : Transition S} {η η' : Rows ℤ S}

/-- Formula (8.1) with the actual update set of (8.2). -/
theorem actual (h : ACA Tr η) (t : ℕ) : η (t+1) = step Tr (η t) (updates η t) := by
  ext x
  rw [step]
  split
  · rename_i a
    exact (h x t).resolve_left a
  · rename_i a
    exact Classical.byContradiction a

/-- Definition 8.1 is equivalent to permitting arbitrary subsets
to apply the transition at each date, as in (8.1). -/
theorem aca_iff : ACA Tr η ↔ ∀ t, ∃ U, η (t+1) = step Tr (η t) U := by
  constructor
  · exact fun h t => ⟨_,actual h t⟩
  · intro h x t
    obtain ⟨U,e⟩ := h t
    rw [e,step]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Every site changing in a step was free on the previous row. -/
theorem updates_free (h : ACA Tr η) (t : ℕ) : updates η t ⊆ free Tr (η t) := by
  intro x moves fixed
  exact moves (((h x t).resolve_left moves).trans fixed)

/-- The initial configuration and actual update sets uniquely
determine all rows, as asserted after (8.2). -/
theorem determined (a : ACA Tr η) (b : ACA Tr η') (start : η 0 = η' 0)
    (same : ∀ t, updates η t = updates η' t) : η = η' := by
  funext t
  induction t with
  | zero => exact start
  | succ t ih => rw [actual a,actual b,same,ih]

/-- Updating every site gives one valid asynchronous trajectory. -/
theorem parallel (Tr : Transition S) (ξ : Config ℤ S) : ACA Tr (evolve Tr ξ) :=
  fun _ _ => Or.inr rfl

/-- The effective age increases exactly on an actual change. -/
theorem effective_step (η : Rows ℤ S) (x : ℤ) (t : ℕ) :
    effective η x (t+1) = if η (t+1) x = η t x then effective η x t else effective η x t+1 := by
  by_cases e : η (t+1) x = η t x <;> simp [effective,indicator,updates,e]

/-- From a fixed state, a step at a distinct site leaves the
specified state untouched. -/
theorem other (Tr : Transition S) (ξ : Config ℤ S) {x y : ℤ} (e : y ≠ x) :
    step Tr ξ {x} y = ξ y := by simp [step,e]

/-- At the chosen site the new state is exactly the transition. -/
theorem chosen (Tr : Transition S) (ξ : Config ℤ S) (x : ℤ) :
    step Tr ξ {x} x = nextRow Tr ξ x := by simp [step]

/-- For commutativity it is sufficient that an earlier update at
a distinct free site leaves the pending transition unchanged. -/
theorem commute_of_preserved
    (h : ∀ ξ, ∀ x ∈ free Tr ξ, ∀ y ∈ free Tr ξ, x ≠ y →
      nextRow Tr (step Tr ξ {x}) y = nextRow Tr ξ y) : commutative Tr := by
  intro ξ x hx y hy e
  ext z
  by_cases l : z = x
  · subst z
    rw [twice,twice,other _ _ e,chosen,chosen,h ξ y hy x hx e.symm]
  by_cases r : z = y
  · subst z
    rw [twice,twice,other _ _ e.symm,chosen,chosen,h ξ x hx y hy e]
  rw [twice,twice,other _ _ r,other _ _ l,other _ _ l,other _ _ r]

end
end Gacs.Paper.Eight
