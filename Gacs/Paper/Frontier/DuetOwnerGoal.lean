module

public import Gacs.Paper.Frontier.CradleFamily
public import Gacs.Paper.Frontier.DuetDatedBallot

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

def LoneOwner : Prop :=
  ∀ {g : Goal} {j : MachineStage g} (e : j.Task) {y : ℤ} {t : Time},
    j.startBirth → PaidArc e j.s.next.high → e.u ≤ j.s.next.high →
    t+3*j.s.high ≤ e.u → belonging j.A e.x y t →
    ∃ u d, u+1033*(j.s.Q:Time)*j.s.high ≤ t ∧ LocalBallot e u d

def EarlyBallot : Prop :=
  ∀ {g : Goal} {j : MachineStage g} (e : j.Task), e.Struck → j.startBirth →
    ∀ s : Six.Schedule (completed e).window, ¬NotEarly e s →
    e.u ≤ j.s.next.high →
    ∃ u d, u+1033*(j.s.Q:Time)*j.s.high ≤ e.u ∧ LocalBallot e u d

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

