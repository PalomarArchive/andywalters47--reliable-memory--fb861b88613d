module

public import Gacs.Paper.Frontier.ShelterObserved
public import Gacs.Paper.Frontier.WorkBandActual

/-! §19.9 and §§8–9. On either recovered pass, local input pins
force an exact row-zero reset of the real interpreter. No low row
at the beginning of the period and no intact earlier pass assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}



open Caller.Field Live.Parity.Height Live.Recover

def BootGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val}
    (e : j.Task) (restore : GTargets.actual) (init : j.startBirth) (q : Choice),
    let p := read e restore init q.other
    let w := select e restore init q
    let r := alternative (skip e restore init) q.other
    Narrow j e.x p.a p.b r (arg g e w) →
    (watch Assembly.receiver g e (report g e w)).starts
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
