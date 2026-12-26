module

public import Gacs.Paper.Gap15.ClockRecoveryFocus

/-! G · §17.2 → §20.2. Both clocks now call the same recovery premise. The only remaining trace demands are consecutive duplicate readings, specific retirement failures and the near-terminal strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



def traceWork :=
  e.remaining ∧ ∃ w v, e.Record e.v w v ∧ 3*j.s.high ≤ w ∧
    j.protectedBand e.y e.a (leadIn j.s w) e.v ∧
    ((¬e.roomAt w ∧ ∃ a z, e.Successive a z w) ∨ (e.roomAt w ∧ e.Focus w))

theorem narrow (f : funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (work : j.restoredOnDemand) (h : e.caseWork) : e.traceWork := by
  obtain ⟨left,w,v,d,start,guarded,why⟩ := h
  refine ⟨left,w,v,d,start,guarded,why.imp_right ?_⟩
  exact fun r => ⟨r.1,e.focus f room left.1 d start (e.serviced f room work left d start r.1 r.2)⟩

theorem restoredBound (f : funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (init : j.startBirth) (work : j.restoredOnDemand)
    (standby : e.traceWork → Stage.WatchSeat j.s)
    (trace : ∀ h, let z := standby h; Delay j.r j.h e.u (e.point z) z.turns z.cap)
    (wind : ∀ h, let z := standby h; j.nearTurn (e.point z) z.turns)
    (price : ∀ h, 2*(standby h).cap ≤ j.s.plan.R*j.s.Q) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  have g := e.narrow f room work
  exact e.recordBound f room init (fun h => standby (g h)) (fun h => trace (g h))
    (fun h => wind (g h)) (fun h => price (g h))

end Stage.Pending

end
end Gacs.Paper.Frontier
