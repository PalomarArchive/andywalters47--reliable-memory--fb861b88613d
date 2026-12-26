module

public import Gacs.Paper.Gap15.ClearArea
public import Gacs.Paper.Gap15.Facing

/-! G → 15.16. Derive moving-edge evidence from D15.15 and the damage-free area, including the terminal instant. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {x l r : ℤ} {n i j : ℕ} {a t u v : Time}

namespace Boundary
variable {b : Boundary p n}

/-- Geometric inclusion alone, with no switch or clock conditions. -/
def contained (b : Boundary p n) (l r : ℤ) := ∀ i ≤ n, b.site i ∈ Set.Icc l r

/-- At any visited point the strip supplies the same guard
even if this visit lies outside the final opening. -/
theorem contained.atVisit (bound : b.contained l r)
    (c : clearArea A l r (b.time 0) b.endTime)
    (h : i ≤ n) (f : b.time i ≤ t) (e : t ≤ b.endTime) :
    Fourteen.guard A.M A.h (b.site i) t true := by
  have w := (b.time_mono (Nat.le_succ_of_le h) (Nat.zero_le _)).trans f
  exact c.guard (bound i h) (w.trans_lt (lt_add_of_pos_right _ (A.M.P.pos.trans_le A.M.P.ordered))) e

/-- D15.15 weak intervals, the exposed endpoint and an actual
clean rectangle imply the entire Moving input of the opening
theorem. No birth exclusion or donor survival is hypothesised. -/
theorem Face.moving (f : b.Face) (bound : b.contained l r)
    (c : clearArea A l r (b.time 0) b.endTime)
    (ready : 2*A.M.P.upper ≤ b.time 0) : b.Moving where
  departures := by
    intro i hi _
    exact ⟨⟨b.time i,f.strict _ hi,fun t e => f.alive i hi.le t ⟨e.1.le,e.2⟩⟩,
      bound.atVisit c hi.le (b.ordered _ hi.le)
        (b.time_mono le_rfl (Nat.succ_le_succ hi.le))⟩
  weak := fun _ hi _ d g => f.noChild hi d g
  tests := by
    intro i hi u e
    exact c.viewAt ready (bound i hi) ⟨(b.time_mono (Nat.le_succ_of_le hi)
      (Nat.zero_le i)).trans e.1,e.2.le.trans (b.time_mono le_rfl (Nat.succ_le_succ hi))⟩
  guard := fun _ hi _ e _ => bound.atVisit c hi e.1.le e.2

end Boundary

end
end Gacs.Paper.Gap15
