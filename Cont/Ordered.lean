module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith

/-! **Conversion of an arm whose cells finish in order**, on a record of the row by dates. Position 0 is next to the root,
positions grow outward. `arm i n`, `mem i n`: at date n position i holds an arm cell, or the converted member. A call which writes at
date n+1 has read all neighbours at one date u of the last H dates.

The one clause which the present machine does not give is `wait`: a finishing arm cell has read its outer neighbour at the last age,
if that is still an arm cell. From it: two neighbours are siblings at every date, except that an inner arm cell at the last age may
stand beside an outer member, for less than two dwells (`joined`, `brief`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth

structure Turning (H U Q N : ℕ) (arm mem : ℕ → ℕ → Prop) (age : ℕ → ℕ → ℕ) : Prop where
  one : ∀ i n, arm i n → ¬mem i n
  stays : ∀ i n, n+1 ≤ N → mem i n → ¬arm i (n+1)
  cap : ∀ i n, arm i n → age i n+1 ≤ U
  mono : ∀ i n, n+1 ≤ N → arm i n → arm i (n+1) → age i n ≤ age i (n+1)
  -- March of an arm cell
  march : ∀ i n, i < Q → H ≤ n → n+1 ≤ N → arm i n → arm i (n+1) → age i (n+1) ≠ age i n →
    age i (n+1) = age i n+1 ∧ ∃ u, u ≤ n ∧ n < u+H ∧ arm i u ∧ age i u = age i n ∧
      (i+1 < Q → arm (i+1) u → age (i+1) u ≤ age i u → age i u ≤ age (i+1) u+1 → age i u ≤ age (i+1) u) ∧
      (∀ k, k+1 = i → arm k u → age i u ≤ age k u → age k u ≤ age i u+1 → age i u+1 ≤ age k u)
  -- Finish of an arm cell, with the order
  wait : ∀ i n, i < Q → H ≤ n → n+1 ≤ N → arm i n → mem i (n+1) →
    age i n+1 = U ∧ age i (n+1) = 0 ∧ ∃ u, u ≤ n ∧ n < u+H ∧ (i+1 < Q → arm (i+1) u → age (i+1) u+1 = U)
  -- a member at age 0 does not leave a sibling at the last age
  hold : ∀ i n, i+1 < Q → H ≤ n → n+1 ≤ N → mem i n → mem i (n+1) → age i n = 0 → age i (n+1) ≠ 0 →
    ∃ u, u ≤ n ∧ n < u+H ∧ mem i u ∧ ¬(arm (i+1) u ∧ age (i+1) u+1 = U)
  -- an arm cell at the last age which need not wait finishes within two dwells
  ends : ∀ i n, i < Q → H ≤ n → n+2*H ≤ N → (∀ m, n ≤ m → m ≤ n+2*H → arm i m) → age i n+1 = U →
    (i+1 < Q → ∀ m, n ≤ m → m ≤ n+2*H → arm (i+1) m → age (i+1) m+1 = U) → False

/-- The states of two neighbours, the first nearer the root. -/
def Joint (U : ℕ) (arm mem : ℕ → ℕ → Prop) (age : ℕ → ℕ → ℕ) (i n : ℕ) : Prop :=
  (arm i n → arm (i+1) n → age (i+1) n ≤ age i n ∧ age i n ≤ age (i+1) n+1) ∧
  (mem i n → arm (i+1) n → age i n = 0 ∧ age (i+1) n+1 = U) ∧
  (arm i n → mem (i+1) n → age i n+1 = U)

namespace Turning
variable {H U Q N : ℕ} {arm mem : ℕ → ℕ → Prop} {age : ℕ → ℕ → ℕ} (T : Turning H U Q N arm mem age)
include T

end Turning
end Gacs.Paper.SteadyBirth
