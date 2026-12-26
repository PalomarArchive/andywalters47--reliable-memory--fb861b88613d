module

public import Gacs.Paper.S15.Within

/-! §15.1. Once a forward path has
gone farther from the center than the
number of remaining sideways moves, it
can never return to the center on this
segment. No time estimate is needed here. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q i : Event} {ps : List Event}

/-- The first edge pays exactly the
amount removed from the suffix budget. -/
theorem head_cost (p q : Event) (ps : List Event) :
    missed A p (q::ps) = paidSide A p q + missed A q ps := rfl

/-- A forward path on the left of its
common center cannot reach it with fewer
exceptional steps than its initial distance. -/
theorem from_left (h : Chain (withinStep A) p ps q)
    (a : addrAt A p + (missed A p ps : ℤ) < center s) (v : vertex p ps i) :
    addrAt A i < center s := by
  induction h with
  | nil p =>
    have u : i = p := by simpa [vertex] using v
    rw [u]; omega
  | @step p r q ps e _ ih =>
    rcases List.mem_cons.mp v with t|t
    · rw [t]; omega
    apply ih _ t
    rw [head_cost] at a
    rcases within_move A e with d|(⟨_,d⟩|⟨d,_⟩)|⟨d,b⟩
    · omega
    · omega
    · omega
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at b
    omega

/-- The analogous barrier applies when
the route starts to the right. -/
theorem from_right (h : Chain (withinStep A) p ps q)
    (a : center s + (missed A p ps : ℤ) < addrAt A p) (v : vertex p ps i) :
    center s < addrAt A i := by
  induction h with
  | nil p =>
    have u : i = p := by simpa [vertex] using v
    rw [u]; omega
  | @step p r q ps e _ ih =>
    rcases List.mem_cons.mp v with t|t
    · rw [t]; omega
    apply ih _ t
    rw [head_cost] at a
    rcases within_move A e with d|(⟨d,_⟩|⟨_,d⟩)|⟨d,b⟩
    · omega
    · omega
    · omega
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at b
    omega

/-- The entire segment lies in one
half, enlarged past the center by the
number of allowed exceptional steps. -/
theorem center_band (h : Chain (withinStep A) p ps q) {m : ℕ} (u : missed A p ps ≤ m) :
    (∀ i, vertex p ps i → center s - m ≤ addrAt A i) ∨
    (∀ i, vertex p ps i → addrAt A i ≤ center s + m) := by
  induction h with
  | nil p =>
    simp only [vertex,List.mem_singleton,forall_eq]
    omega
  | @step p r q ps e t ih =>
    by_cases l : addrAt A p < center s - m
    · right; intro i v
      have j := from_left A (.step e t) (by omega) v
      omega
    by_cases rgt : center s + m < addrAt A p
    · left; intro i v
      have j := from_right A (.step e t) (by omega) v
      omega
    rw [head_cost] at u
    rcases ih (by omega) with low|high
    · left; intro i v
      rcases List.mem_cons.mp v with a|a
      · rw [a]; omega
      exact low _ a
    right; intro i v
    rcases List.mem_cons.mp v with a|a
    · rw [a]; omega
    exact high _ a

end
end Gacs.Paper.Fifteen
