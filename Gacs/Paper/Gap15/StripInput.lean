module

public import Gacs.Paper.Gap15.SurveyInput
public import Gacs.Paper.Gap15.StripTest

/-! G → 15.16. From D15.15 and a single damage-free area to the entire swept-strip test, retaining exit geometry and the germ writer explicitly. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {x l r : ℤ} {n i j : ℕ} {a t u v : Time}

namespace Boundary
variable {b : Boundary p n}

/-- The geometric hypotheses at the final edge are retained,
including that the left cutoff stays inside its colony. Every
per-event test in Observations follows from the same clear area.
The local 14.15 germ-order condition is still explicit. -/
theorem Face.observations (f : b.Face) (bound : b.contained l r)
    (c : clearArea A l r (b.time 0) b.endTime)
    (ready : 2*A.M.P.upper ≤ b.time 0)
    (g : Ground A) (w : A.M.B = s.B) (low : A.M.P.lower = s.low)
    (orders : germOrders A)
    (limit : b.endTime ≤ b.time 0+splitDuration s)
    (exit : (radius:ℤ) ≤ b.shift n ∨ b.time 0+splitDuration s ≤ b.endTime)
    (inner : innerAddr s (addrAt A (b.edge 0)))
    (start : b.baseHere 0 ≤ b.site 0) : b.Observations := by
  have h : (b.strip 0).l = b.site 0 := by simp [strip]
  have q : A.M.P.upper ≤ b.time 0 := by
    rw [two_mul] at ready
    exact le_self_add.trans ready
  refine ⟨⟨f.surveys bound c ready g w low,limit,exit,inner,start⟩,
    ⟨q,orders,?_⟩,fun _ hi _ e _ d => bound.views c ready w hi e d⟩
  rw [h]
  exact fun _ e => c.viewAt ready (bound 0 (Nat.zero_le _)) e

end Boundary

end
end Gacs.Paper.Gap15
