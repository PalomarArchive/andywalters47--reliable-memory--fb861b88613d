module

public import Gacs.Paper.S17.ApertureFresh

/-! §17.2. Remove the order of birth and orientation of the fresh face. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {dir : Bool} {u : Time}

/-- Return one pitch across the same edge. -/
theorem opposite_pitch (j : Stage p d) (x : ℤ) (dir : Bool) :
    near j.A (near j.A x dir) (!dir) = x := by
  cases dir <;> simp [Gap15.near,Ten.shift]

/-- Local contact may be observed at either end of the same edge. -/
theorem opposite_contact : j.contact (near j.A x dir) (!dir) t ↔ j.contact x dir t := by
  unfold contact
  rw [opposite_pitch]
  refine ⟨fun h => ?_,Thirteen.swap _ _ _⟩
  simpa using Thirteen.swap _ _ _ h

/-- The second member can be older, younger or simultaneous.
The older member either has its own fresh charge, or predates
the observed grant by at least two high dwells. -/
theorem grant_lock (f : funded j.s) (left : MemberRun j.A x a b)
    (right : MemberRun j.A (near j.A x dir) t b)
    (initial : j.FreshRun x a)
    (other : t+2*j.A.M.P.upper ≤ a ∨ j.FreshRun (near j.A x dir) t)
    (first : a ≤ u) (second : t ≤ u) (last : u ≤ b)
    (meet : j.contact x dir u) : j.contact x dir b := by
  rcases le_or_gt t a with earlier|later
  · apply opposite_contact.mp
    refine fresh_lock f right ?_ earlier other ?_ ⟨first,last⟩ (opposite_contact.mpr meet)
    · rwa [opposite_pitch]
    rwa [opposite_pitch]
  exact fresh_lock f left right later.le (.inr initial)
    (other.resolve_left (fun e => later.not_ge (le_self_add.trans e))) ⟨second,last⟩ meet
end Stage

end
end Gacs.Paper.Frontier
