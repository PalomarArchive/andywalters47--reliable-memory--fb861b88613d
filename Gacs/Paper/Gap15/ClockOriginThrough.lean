module

public import Gacs.Paper.Gap15.ClockOriginFate

/-! G · §19.5 → §20.2. Until the guard first fails, the accepted word funds a clock run to the price of the cut, unless adjacent members actually disagree at that cut. -/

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


def beforeStrike (w t b : Time) :=
  t ≤ b ∧ e.runTo w t ∧ Doom.pricedEnd j e.y t b ∧ (t=b ∨ e.atDecision w t)

def dissentAt (w t b : Time) :=
  t ≤ b ∧ e.atDecision w t ∧ Doom.dissent j e.y t

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem through (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (cost : 3*j.s.high ≤ w) (hi : w ≤ b) (stop : b ≤ e.v)
    (dry : j.clearBand e.y (leadIn j.s w) b) :
    (∃ t, e.beforeStrike w t b) ∨ ∃ t, e.dissentAt w t b := by
  rcases e.sweep f room d.word.1.1 cost hi dry with run|⟨t,tb,g⟩
  · exact .inl ⟨b, le_rfl, run, .inl (by unfold splitEnd; exact le_self_add), .inl rfl⟩
  rcases d.cut_price f room cost stop dry g with pay|dis
  · exact .inl ⟨t,tb,g.1,pay,.inr g⟩
  exact .inr ⟨t,tb,g,dis⟩

theorem dry_dissent (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (cost : 3*j.s.high ≤ w) (early : e.roomAt w)
    (dry : j.clearBand e.y (leadIn j.s w) e.v) : ∃ t, e.dissentAt w t e.v := by
  apply (d.through f room cost d.order le_rfl dry).resolve_left
  rintro ⟨t,_,run,done,_⟩
  exact (run.pay early debt cost).not_ge done.limit

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
