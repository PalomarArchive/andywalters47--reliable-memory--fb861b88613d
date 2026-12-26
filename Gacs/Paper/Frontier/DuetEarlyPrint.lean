module

public import Gacs.Paper.Frontier.DuetViewedPrint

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

theorem earlyPrint : EarlyPrint := by
  intro g j e wet init s strike early
  have cap := Post.firstCut (Ribbon.receiver305 g) j e (Assembly.receiver.room g) init
  obtain ⟨w,d,stop,v,row,ballots⟩ := earlyBallot e wet init s strike early
  obtain ⟨m,shield,dry⟩ := commonSpace e s cap
  have arc := fullArc e wet init s strike
  have time : w ≤ e.u := le_self_add.trans stop
  refine ⟨w,d,m,⟨⟨v,row,ballots⟩,time,shield,?_⟩,?_⟩
  · intro f good k x t range
    let i := Caller.offset j.s f k
    have on : i < j.s.Q := Scalar.inside (s:=j.s) (Ribbon.receiver305 g).scale f k
    have same : Stage.around i (Twelve.reach+108) i := by unfold Stage.around;omega
    have cut := (dry f good k).2 i same
    exact viewedPrint e arc on cut (early.trans le_add_self)
      (row.floor.trans (row.inside.trans range.1).le) range.2
  intro f _ k
  exact Cradle.Glass.dated (Ribbon.receiver305 g) j row ballots f k

#print axioms earlyPrint

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

