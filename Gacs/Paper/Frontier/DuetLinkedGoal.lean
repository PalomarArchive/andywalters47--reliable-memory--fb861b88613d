module

public import Gacs.Paper.Frontier.DuetHeritage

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

/-- The preceding grid reading still displays an occupied upper cell. -/
def Earlier (e : j.Task) :=
  ∃ n : ℕ, (n:Time)+1 = e.u ∧ j.U.L.present (decoded j.r j.h e.x n)

structure Linked (e : j.Task) (w z : Time) : Prop where
  prev : captures j.r j.h e.x w
  step : w < z
  next : z < e.u
  late : highRow j.r j.h e.x z
  full : members j.r j.h e.x z
  linked : linkedDates j.r j.h e.x w e.u
  gap : ∀ v, w < v → v < e.u → ¬captures j.r j.h e.x v
  lag : e.u < w+2*j.s.next.high + (Nineteen.lookback j.s:Time)+1

def PairedSource : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → j.startBirth → ∀ (s : Six.Schedule (completed e).window),
    ¬NotEarly e s → Earlier e → ∃ w z, Linked e w z ∧
      3*j.s.high ≤ w ∧ j.clearBand e.x (leadIn j.s w) (e.u-18*j.s.high)

def OldSurvey : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    e.Struck → j.startBirth → ∀ (s : Six.Schedule (completed e).window),
    ¬NotEarly e s → Earlier e → ∃ w z b, Linked e w z ∧
      b+18*j.s.high ≤ e.u ∧
      Caller.Field.Survey (Ribbon.receiver305 g) j e.x (seedAt j.s w) b (j.s.Q/2)


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

