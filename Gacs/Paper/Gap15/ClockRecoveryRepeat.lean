module

public import Gacs.Paper.Gap15.ClockRecoveryFinal
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! G · §17.2 → §20.2. A clear pair of consecutive equal accepted readings cannot come from unanimous retirement. With any retiring pitch there was a real split, hence contrary panels for every legal way of reading the panel. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



namespace Successive
variable {e : j.Pending} (obs : e.Successive w u t)
include obs

theorem not_unanimous (f : funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (dry : j.clearBand e.y (leadIn j.s w) t) (stop : t ≤ e.v)
    (date : b ≤ u) (go : e.atDecision w b) :
    ¬Doom.agreed j e.y b := by
  intro all
  apply Doom.no_return e (e.body f go.1.2) room (t:=t) _ go.2.1 _ go.2.2 all
    (.inr ⟨date.trans obs.repeated.step.le,obs.repeated.fresh.2.1⟩)
  · intro y g
    obtain ⟨z,_,time,span,read⟩ := obs.coverage _ ⟨go.1.1.trans g.1,g.2.trans stop⟩
    exact ⟨z,time,span,read⟩
  exact fun y g z l h => dry _ g _ (le_self_add.trans_lt l) h

theorem witnessed (f : funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (dry : j.clearBand e.y (leadIn j.s w) t) (stop : t ≤ e.v)
    (date : b ≤ u) (go : e.atDecision w b)
    (retiring : ∃ k < j.s.Q, (stateRow j.r j.h e.y b k).doomed = true) :
    e.panelDispute (seedAt j.s w) b := by
  have split := Doom.divide retiring (obs.not_unanimous f room dry stop date go)
  have young := (obs.repeated.old.1.1.2.1 _ (le_self_add.trans (seed_date obs.initial).le)
    (seed_date obs.initial).ge).2
  intro panel law
  exact Ballot.direct law (e.body f go.1.2) (room_of_width j.s room) young
    (Ballot.lead_time go.2.1) go.2.2 split

end Successive

end Stage.Pending

end
end Gacs.Paper.Frontier
