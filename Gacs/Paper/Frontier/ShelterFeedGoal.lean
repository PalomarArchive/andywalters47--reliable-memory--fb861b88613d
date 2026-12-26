module

public import Gacs.Paper.Frontier.ShelterBoot

/-! §19. Only source pins actually addressed by the program
must be correct. The central decoder takes its own sampled work
track. Equality to the task's captured home word is the remaining
coding requirement. Neither neighbour need have been read at Compute. -/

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


def Record.home (p : Record e r) :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util
    (Serving.snap j e.x p.dates (jobBegin j.s r 1))

def FeedGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val}
    (e : j.Task) (restore : GTargets.actual) (init : j.startBirth) (other : Bool),
    let p := read e restore init other
    let w := select e restore init (picked e restore init other)
    let r := alternative (skip e restore init) other
    p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u) →
    Feeds j e.x p.a p.b r (arg g e w) ∧
    (watch Assembly.receiver g e (report g e w)).starts
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
