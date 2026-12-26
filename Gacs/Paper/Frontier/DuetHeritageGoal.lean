module

public import Gacs.Paper.Frontier.DuetArc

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

/-- Lag paid by a single safe endpoint, without a cone as wide
as 1800 colonies or any external guarantee on the prior period. -/
def Lag : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    j.startBirth → BackArc e → 1200*(j.s.Q:Time)*j.s.high < e.u

/-- The physical writer is either an earlier member or an old
nonmember with a dated ballot. Retain the times in either case. -/
def Heritage : Prop :=
  ∀ {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    j.startBirth → BackArc e → ∃ a u v t : Time,
      2*j.s.high ≤ a ∧ a+267*j.s.high < u ∧ u+oldLag j.s j.s.Q = t ∧
      v+2*j.s.high = t ∧ t+500*(j.s.Q:Time)*j.s.high = e.u ∧
      (a = 2*j.s.high ∨ a+5000000*(j.s.Q:Time)*j.s.high = u) ∧
      ((∃ y w, w ∈ Set.Icc v t ∧ belonging j.A e.x y w) ∨
         ∃ d, Cradle.Splice.Voted j e.x a u d)


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

