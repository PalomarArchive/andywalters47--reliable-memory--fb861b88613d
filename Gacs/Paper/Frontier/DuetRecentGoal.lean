module

public import Gacs.Paper.Frontier.DuetHeritage
public import Gacs.Paper.Frontier.DuetOldWord
public import Gacs.Paper.Frontier.DuetLetters

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

/-- The first common crossing of the print range should lie
in the actual dry strip preceding the post-capture impact. -/
def LocalBallot (e : j.Task) (u : Time) (dye : Bool) : Prop :=
  ∃ v, Studio j e.x v u dye ∧ Cradle.Glass.Two (a:=Ribbon.receiver305 g) j e.x v u

def RecentGoal : Prop :=
  ∀ {g : Goal} {j : MachineStage g} (e : j.Task) {a u : Time} {dye : Bool},
    j.startBirth → BackArc e → a+j.s.high < u →
    u+1033*(j.s.Q:Time)*j.s.high = e.u → Cradle.Splice.Voted j e.x a u dye →
    (∀ k, Ramp j e.x u dye k → e.u ≤ (k:Time)+reachSpan j.s) →
    LocalBallot e u dye

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

