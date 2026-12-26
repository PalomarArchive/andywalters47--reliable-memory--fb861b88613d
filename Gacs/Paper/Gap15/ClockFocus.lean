module

public import Gacs.Paper.Gap15.ClockThreat

/-! G · §16.4 → §20.2. Every remaining wait has a physical obstruction on the actual trajectory. The trace input may use the obstruction, the selected dates and the exact earlier placement of damage. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


theorem classify (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (unpaid : e.unresolved) : e.Trouble := by
  by_cases dry : j.clearBand e.y e.u e.v
  · exact e.first_block f room unpaid le_rfl (le_self_add.trans le_self_add) dry
  have hit : ∃ z w, j.strike e.y e.u e.v z w := by
    unfold clearBand at dry
    push Not at dry
    obtain ⟨z,g,w,l,h,bad⟩ := dry
    exact ⟨z,w,g,l,h,bad⟩
  obtain ⟨b,u,start,bv,bu,span,left,right⟩ := (j.split_band e.band e.order).resolve_left dry
  rcases le_or_gt b (windowEnd j.s e.u) with short|deep
  · exact e.first_block f room unpaid (start.trans bu)
      (span.trans (add_le_add_left short _)) right
  exact e.facing_island f room unpaid hit deep.le bv bu span
    (left.resolve_left (fun h => (h.le.trans le_self_add).not_gt deep)) right

def remaining := e.unresolved ∧ e.Trouble

theorem focused (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (standby : e.remaining → Stage.WatchSeat j.s)
    (trace : ∀ h, let z := standby h; Delay j.r j.h e.u (e.point z) z.turns z.cap)
    (wind : ∀ h, let z := standby h; j.nearTurn (e.point z) z.turns)
    (price : ∀ h, 2*(standby h).cap ≤ j.s.plan.R*j.s.Q) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  have narrowed (h : e.unresolved) : e.remaining := ⟨h,e.classify f room h⟩
  exact e.ongoing_bound f room e.band (fun h => standby (narrowed h))
    (fun h => trace (narrowed h)) (fun h => wind (narrowed h)) (fun h => price (narrowed h))


end Stage.Pending

end
end Gacs.Paper.Frontier
