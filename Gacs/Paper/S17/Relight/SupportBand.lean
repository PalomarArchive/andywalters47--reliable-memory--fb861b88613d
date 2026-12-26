module

public import Gacs.Paper.S17.Relight.SupportGoal

/-! §17.2. Use the actual occupants of a stationary band. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}


namespace Support
variable {r : Rims j.s} {u : Time}

/-- During the interval any member of the row that is observed
must already be present at the start. Exterior membership is supplied
by planted. This does not constrain other occupants' states. -/
structure Fixed (j : Stage p d) (x : ℤ) (r : Rims j.s) (a b : Time) : Prop where
  order : a ≤ b
  safe : j.watchedRow x a b
  stay : Retained j.A x a b
  outside : ∀ k < j.s.Q, k < r.L ∨ r.R ≤ k → member j.A (Seventeen.baseAt j.A x k) a
  early : ∀ k < j.s.Q, ∀ t ∈ Set.Icc a b, member j.A (Seventeen.baseAt j.A x k) t →
    member j.A (Seventeen.baseAt j.A x k) a
  age : ∀ n, r.L ≤ n → n < r.R →
    Seventeen.young j.A (Seventeen.baseAt j.A x n) a b

variable (h : Fixed j x r a b)
include h

/-- A member sighting in this slot gives the entire uninterrupted
column, even when that sighting was at a non-switch instant. -/
theorem Fixed.run (on : k < j.s.Q) (when₀ : t ∈ Set.Icc a b)
    (member₀ : member j.A (Seventeen.baseAt j.A x k) t) :
    MemberRun j.A (Seventeen.baseAt j.A x k) a b :=
  retained_run h.stay h.safe.checks on le_rfl h.order le_rfl (h.early _ on t when₀ member₀)

/-- Across either direction, the neighboring member is recovered
from the real sibling observation. Only the opening needs the young
nonmember estimate. -/
theorem Fixed.peer {dir : Bool} (f : funded j.s) (on : k < j.s.Q)
    (when₀ : t ∈ Set.Icc a b) {y : ℤ}
    (eq : near j.A y dir = Seventeen.baseAt j.A x k)
    (alive : member j.A y t)
    (interior : ¬endCell dir (j.A.F (j.A.h y t)).toHead)
    (meet : j.contact y dir t) :
    MemberRun j.A (Seventeen.baseAt j.A x k) a b := by
  by_cases out : k < r.L ∨ r.R ≤ k
  · exact h.run on ⟨le_rfl,h.order⟩ (h.outside k on out)
  have back : near j.A (Seventeen.baseAt j.A x k) (!dir) = y := by
    rw [←eq,opposite_pitch]
  have claim := actual_peer (j:= !dir) (h.safe k on) j.ground (j.protocol f).table
    when₀.1 when₀.2 (h.age k (by omega) (by omega))
  rw [back,Bool.not_not] at claim
  unfold contact at meet
  rw [eq] at meet
  exact h.run on when₀ (claim alive interior meet)
end Support
end Stage

end
end Gacs.Paper.Frontier
