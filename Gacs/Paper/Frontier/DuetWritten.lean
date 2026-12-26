module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.BankHold
public import Gacs.Paper.Frontier.GuardPrintErased
public import Gacs.Paper.Frontier.WorkBandAllJobs
public import Gacs.Paper.Frontier.WorkBandChoice
public import Gacs.Paper.Frontier.WorkBandActive
public import Gacs.Paper.Frontier.DuetFindCut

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

/-- A continuing row has one physical codeword even if this is
the first write following a blank message. This proof does not
require the previous task's input words to have been correct. -/
theorem written : Written := by
  intro g j e w z b c hold scar
  let A := Ribbon.receiver305 g
  let x := atMachine A j e.x (seedAt j.s w) b
  have ridge := c.stretch
  have data : Two j e.x (seedAt j.s w) b x := actualFeeds A j ridge
  have kept : (issued A j x).kind ≠ .vac := by
    intro dead
    have on : 0 < j.s.Q := by have := (stages j.s).1; omega
    have die := (WorkBand.retire A j ridge data on).trans (decide_eq_true (.inr dead))
    exact Bool.false_ne_true ((hold 0 on).symm.trans die)
  by_cases empty : x.center.2.1.kind = .vac
  · have on : 0 < j.s.Q := by have := (stages j.s).1; omega
    have die := (WorkBand.retire A j ridge data on).trans (decide_eq_true (Or.inl empty))
    exact (Bool.false_ne_true ((hold 0 on).symm.trans die)).elim
  have clean : j.proper x := WorkBand.Cycle.machineClean A j
  have live : (j.U.Tr x).1.kind ≠ .vac := fun bad =>
    kept (by rw [WorkBand.Finish.issuedExact A j clean];exact bad)
  exact ⟨_,fun f _ k => WorkBand.Banks.holdWord A j ridge data clean empty live f k⟩

#print axioms written

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
