module

public import Gacs.Paper.Gap15.ClockOriginRebound

/-! G · §19.5 → §20.2. Failure to restart from an ordinary young run requires a hit in a member guard. A protected central band still survives beyond the recovery deadline. -/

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


structure Injury (w b u : Time) : Prop extends e.After w b u where
  damage : ∃ k < j.s.Q, ∃ t ∈ Set.Ioc b (u+3*j.s.high), ∃ z q,
    j.strike e.y (leadIn j.s w) e.v z q ∧ |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) ∧
    ¬guard j.M j.h (Nineteen.place j.s e.y k) t true
  survived : ∃ i, Core j.s i ∧ e.serviceBand b i
  lost : ¬e.restored b u

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem injured (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (cost : 3*j.s.high ≤ w) (r : e.After w b u)
    (lost : ¬e.restored b u) : e.Injury w b u := by
  have band := d.guard room debt
  have warm := (seed_date cost).le.trans r.before
  have big := room_of_width j.s room
  exact ⟨r,e.guard_loss band f big le_rfl warm r.run r.young r.jump r.close r.time lost,
    e.protected_service band f big le_rfl warm r.run r.young r.time,lost⟩

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
