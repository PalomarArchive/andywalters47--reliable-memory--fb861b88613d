module

public import Gacs.Paper.Gap15.ClockOriginWound

/-! G · §19.5 → §20.2. Classify the remaining obstructions by physical event. A pre-existing stored word can fail only at a divided decision, a near-cut strike, or a real scar that defeats a protected restart. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


structure NearCut (w t b u : Time) : Prop where
  prefixRow : e.beforeStrike w t b
  risk : ¬e.reserveAt t (j.s.Q/2)
  jump : b ≤ u
  close : u ≤ b+36*j.s.high
  clear : j.clearBand e.y (leadIn j.s w) b
  tail : j.clearBand e.y u e.v
  time : t+(bridgeLimit j.s:Time)*j.s.high < e.v
  hit : ∃ z q, j.strike e.y (leadIn j.s w) e.v z q

inductive Cause (w : Time) : Prop
  | first (t : Time) (cut : e.dissentAt w t e.v)
  | divide (b u : Time) (lead : w ≤ b) (jump : b ≤ u) (close : u ≤ b+36*j.s.high)
      (dry : j.clearBand e.y u e.v) (how : b = w ∨ e.After w b u) (after : e.mismatch b u)
  | initial (u : Time) (fault : e.Wound w u)
  | service (b u : Time) (fault : e.Injury w b u)
  | terminal (t b u : Time) (danger : e.NearCut w t b u)

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem beyond (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (cost : 3*j.s.high ≤ w) (early : e.roomAt w)
    (g : e.After w b u) : e.Cause w := by
  by_cases back : e.restored b u
  · exact .divide b u g.before g.jump g.close g.dry (.inr g) (d.rebound f room debt cost early g back)
  exact .service b u (d.injured f room debt cost g back)

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
