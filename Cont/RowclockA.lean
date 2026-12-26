module

public import Cont.ExtinctA

/-! The induction over ages and distances for the clocks of one member row, on a record of the row by dates. The cells
are k < Q, the centre is c. A cell goes one age up when its neighbour toward the centre is one age ahead and its
neighbour away from the centre is level; the centre needs both neighbours level. One age costs 132 upper dwells H, one
step of distance from the centre 66. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
noncomputable section

/-- The distance of the cell k from the centre c. -/
def gap (c k : ℕ) : ℕ := (c-k)+(k-c)

/-- The record of a row. `stall`: a cell which keeps one age below the last for 132 dwells is held by a neighbour at some
date after the first 66 (the sharp stall, for a cell whose counter is not spoiled). `free`: nothing holds a cell whose inner neighbour is ahead and whose outer neighbours are
level. -/
structure Rowclock (H Q c U N : ℕ) (age : ℕ → ℕ → ℕ) (loose : ℕ → ℕ → Prop) : Prop where
  mono : ∀ k a b, k < Q → a ≤ b → b ≤ N → age k a ≤ age k b
  stall : ∀ k a b, k < Q → a+132*H ≤ b → b ≤ N → age k b = age k a → age k b+1 < U →
    ∃ i, a+66*H ≤ i ∧ i ≤ b ∧ ¬loose k i
  free : ∀ k i, k < Q → i ≤ N → age k i+1 < U →
    (k+1 < Q → if k < c then age k i+1 ≤ age (k+1) i else age k i ≤ age (k+1) i) →
    (1 ≤ k → if c < k then age k i+1 ≤ age (k-1) i else age k i ≤ age (k-1) i) → loose k i

namespace Rowclock
variable {H Q c U N : ℕ} {age : ℕ → ℕ → ℕ} {loose : ℕ → ℕ → Prop} (R : Rowclock H Q c U N age loose)
include R

end Rowclock
end
end Gacs.Paper.SteadyBirth
