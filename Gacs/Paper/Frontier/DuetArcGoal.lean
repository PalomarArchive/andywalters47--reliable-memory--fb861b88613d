module

public import Gacs.Paper.Frontier.DuetPriorPin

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

/-- One ancestral search at capture, with all local searches available
strictly before it. No future-wide guard is requested. -/
structure BackArc (e : j.Task) : Prop where
  far : ∃ i < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s e.x i) e.u
  strip : ∀ t, t+3*j.s.high ≤ e.u → e.u ≤ t+reachSpan j.s →
    ∀ i < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s e.x i) t

def BackGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → j.startBirth → ∀ (s : Six.Schedule (completed e).window),
    ¬NotEarly e s → BackArc e


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

