module

public import Gacs.Paper.Gap15.ClockOriginClassify
public import Gacs.Paper.Gap15.ClockOriginConsecutive

/-! G · §19.5 → §20.2. Every long-clock request now includes the actual retained accepted capture and a physical obstruction. The arbitrary stale-start alternative is gone. The remaining trace assumptions are explicit. -/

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


def explanation :=
  ∃ w v, e.Record e.v w v ∧ 3*j.s.high ≤ w ∧
    j.protectedBand e.y e.a (leadIn j.s w) e.v ∧
    ((¬e.roomAt w ∧ ∃ a z, e.Successive a z w) ∨ (e.roomAt w ∧ e.Cause w))

theorem origin (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (init : j.startBirth) (debt : e.unresolved) : e.explanation := by
  obtain ⟨w,v,d⟩ := e.recalled e.order le_rfl
  have cost := d.start room debt init
  refine ⟨w,v,d,cost,d.guard room debt,?_⟩
  by_cases early : e.roomAt w
  · exact .inr ⟨early,d.cause f room debt cost early⟩
  exact .inl ⟨early,d.successive room init early⟩

def caseWork := e.remaining ∧ e.explanation

theorem recordBound (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (init : j.startBirth)
    (standby : e.caseWork → Stage.WatchSeat j.s)
    (trace : ∀ h, let z := standby h; Delay j.r j.h e.u (e.point z) z.turns z.cap)
    (wind : ∀ h, let z := standby h; j.nearTurn (e.point z) z.turns)
    (price : ∀ h, 2*(standby h).cap ≤ j.s.plan.R*j.s.Q) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  have narrow (h : e.remaining) : e.caseWork := ⟨h,e.origin f room init h.1⟩
  exact e.focused f room (fun h => standby (narrow h))
    (fun h => trace (narrow h)) (fun h => wind (narrow h)) (fun h => price (narrow h))

end Stage.Pending

end
end Gacs.Paper.Frontier
