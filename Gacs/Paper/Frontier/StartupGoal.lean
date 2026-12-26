module

public import Gacs.Paper.Frontier.DuetImpactWideGoal
public import Gacs.Paper.S11.StartupGoal
public import Gacs.Paper.S21.StartupGoal

/-! #4867. Removing a point removes all linked lower damage, for every
mark set. A direct hit late enough for the disputed reading must be
marked at its own place and time by the startup observer. Capture guards
the wider area. After installing the observer, these facts discharge
Remote and hence the entire EarlyRest field via Impact.distant. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk.Impact
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Cradle.Glass

def StartupHit : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z w : Time},
    j.startCapture o t → hitAt j.s j.L j.h o 0 false y z →
    w+600*(j.s.Q:Time)*j.s.high ≤ z →
    guarded j.r j.h o 0 true ∧ y ∈ Ten.I j.s.next.B o true ∧
    Ten.point y z ∈ Ten.boot (Eleven.size j.s.plan.large j.s.n)
      (Eleven.size j.s.plan.large (j.s.n+1)) (Ten.damage j.L.L.bad j.h)

def StartupPin : Prop :=
  Ten.LinkedDeletion ∧ Ten.StartupLocal ∧ Eleven.StartupPrices ∧ SelfOrg.StartupExit ∧
  StartupHit ∧ Remote ∧ Cradle.Glass.EarlyRest

end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk.Impact
