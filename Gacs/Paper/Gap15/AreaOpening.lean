module

public import Gacs.Paper.Gap15.StripInput
public import Gacs.Paper.Gap15.PricedOpening

/-! G → 15.16 → 15.17. Compose moving-edge and strip deductions at the working 14.22 rule on one history. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {x l r : ℤ} {n i j : ℕ} {a t u v : Time}

namespace Boundary
variable {b : Boundary p n}

/-- The working assignment delay for 15.16 and 17.2.
Its downstream 15.14/16.4 time allowance is separate. -/
def clearDelay := healSpan*growDelay

/-- Bad-gap opening in the left orientation. Inputs include
the sampled boundary and its weak face, an actual clean
rectangle for all §10 tests, and a time or spatial exit inside
the final colony. Both local writer obligations remain explicit.
There are no per-donor, per-visit or per-strip inspection
hypotheses beyond the supplied boundary. -/
theorem Face.opening (f : b.Face) (bound : b.contained l r)
    (c : clearArea A l r (b.time 0) b.endTime)
    (ready : 2*A.M.P.upper ≤ b.time 0)
    (g : Ground A) (w : A.M.B = s.B) (low : A.M.P.lower = s.low)
    (d : Protocol p) (orders : germOrders A) (clock : ClearClock p clearDelay)
    (limit : b.endTime ≤ b.time 0+splitDuration s)
    (exit : (radius:ℤ) ≤ b.shift n ∨ b.time 0+splitDuration s ≤ b.endTime)
    (inner : innerAddr s (addrAt A (b.edge 0)))
    (start : b.baseHere 0 ≤ b.site 0) :
    Opening A (b.strip (offsetOf 11)) b.endTime (stopAt s + splitYears) :=
  opening_of_timing d (f.observations bound c ready g w low orders limit exit inner start)
    (f.moving bound c ready) clock paidTiming

end Boundary

end
end Gacs.Paper.Gap15
