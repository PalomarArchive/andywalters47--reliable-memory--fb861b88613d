module

public import Gacs.Paper.Gap15.ClockTwoRows

/-! G · §16.4 → §20.2. Restrict the open traceback to histories outside both the physical event count and the warm interval proofs. In particular no delay witness is needed from the frontier on either new class of histories. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

def unresolved :=
  e.outstanding ∧ ¬e.single ∧ ¬e.separated

theorem ongoing_bound (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (paid : j.protectedBand e.y e.a e.u e.v)
    (standby : e.unresolved → Stage.WatchSeat j.s)
    (trace : ∀ h, let z := standby h; Delay j.r j.h e.u (e.point z) z.turns z.cap)
    (wind : ∀ h, let z := standby h; j.nearTurn (e.point z) z.turns)
    (price : ∀ h, 2*(standby h).cap ≤ j.s.plan.R*j.s.Q) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  by_cases clean : e.single
  · exact e.single_bound f room clean
  by_cases split : e.separated
  · exact e.separate_bound f room split
  by_cases delay : e.outstanding
  · have h : e.unresolved := ⟨delay,clean,split⟩
    exact (e.residual (standby h) (trace h) (wind h) (price h)).elim
      (Twenty.upper_margin j.r j.h)
  exact (e.resolved paid delay).elim (Twenty.upper_margin j.r j.h)


end Stage.Pending

end
end Gacs.Paper.Frontier
