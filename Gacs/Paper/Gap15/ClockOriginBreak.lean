module

public import Gacs.Paper.Gap15.ClockOriginCauses

/-! G · §19.5 → §20.2. At a strike following the capture, use its paid ordinary prefix. A clock with enough reserve must reach the edge of that prefix, including the case of a short observation. -/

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


namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem before_island (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (cost : 3*j.s.high ≤ w) (early : e.roomAt w)
    (hit : ∃ z q, j.strike e.y (leadIn j.s w) e.v z q)
    (start : w ≤ b) (stop : b ≤ e.v) (jump : b ≤ u) (span : u ≤ b+36*j.s.high)
    (clear : j.clearBand e.y (leadIn j.s w) b) (tail : j.clearBand e.y u e.v) :
    e.Cause w := by
  rcases d.through f room cost start stop clear with ⟨t,r⟩|⟨t,tb,run,split⟩
  swap
  · exact .first t ⟨tb.trans stop,run,split⟩
  have long := r.2.1.pay early debt cost
  by_cases low : e.reserveAt t (j.s.Q/2)
  swap
  · exact .terminal t b u ⟨r,low,jump,span,clear,tail,long,hit⟩
  have eq : t = b := r.2.2.2.resolve_right (fun h => h.2.2 (by
    unfold reserveAt at low
    unfold belowAt
    omega))
  subst t
  have limit := (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (short_width j.s) zero_le)).trans long.le
  exact d.beyond f room debt cost early ⟨start,r.2.1.2,low,jump,span,tail,limit⟩

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
