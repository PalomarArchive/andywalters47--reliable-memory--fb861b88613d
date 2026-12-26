module

public import Gacs.Paper.Frontier.DuetPassFloor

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

def PaidArc (e : j.Task) (radius : Time) :=
  ∀ t, t+3*j.s.high ≤ e.u → e.u ≤ t+radius →
    ∀ i < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s e.x i) t

def DatedBallot : Prop :=
  ∀ {g : Goal} {j : MachineStage g} (e : j.Task) {a u radius : Time} {dye : Bool},
    j.startBirth → PaidArc e radius → a+j.s.high < u →
    u+3*j.s.high ≤ e.u → Cradle.Splice.Voted j e.x a u dye →
    (∀ k, Ramp j e.x u dye k → (∀ n < k, ¬Ramp j e.x u dye n) →
      e.u ≤ (k:Time)+radius) → LocalBallot e u dye

def FullArcGoal : Prop :=
  ∀ {g : Goal} {j : MachineStage g} (e : j.Task),
    e.Struck → j.startBirth → ∀ s : Six.Schedule (completed e).window,
    ¬NotEarly e s → PaidArc e j.s.next.high

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

