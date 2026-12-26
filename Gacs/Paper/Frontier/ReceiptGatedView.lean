module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.ReceiptWindowGoal

/-! 20.7. Work from the actual staggered read. The same observation
establishes both the local Run and the early switch required by the
induction above, even if no log of stopped unused addresses exists. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem visibleRun (init : j.startBirth) (h : Window g j) (e : j.Task) (clear : e.clearWork) :
    (∃ out, Run Assembly.receiver g e out) ∧
    (Twenty.guarded j.r j.h e.x e.a true → fast g j e) := by
  by_cases w : Twenty.guarded j.r j.h e.x e.a true
  · obtain ⟨thin,one,_⟩ := Gated.exposure e w
    obtain ⟨hi,b,date,paid,last,t,stamp,same⟩ := h e clear w thin (one clear)
    let a := Ribbon.receiver305 g
    have cap := Post.firstCut a j e (Assembly.receiver.room g) init
    have home := (machineHome a j b date cap (taskOld g e init)).trans (Nineteen.retained_at j.gridline cap.self).symm
    have good := machineClean a j (o:=e.x) (lo:=seedAt j.s e.u) (hi:=hi)
    obtain ⟨out,wired⟩ := localExchange g e b init date (actualFeeds a j b) good home paid clear last
    have ports := (congrArg (j.sees) wired.1).trans same
    have reading := asSeen Assembly.receiver g e out ports wired.2.1
    have epoch := earlyTime g j e init clear stamp
    have valid := momentClean g j e ⟨stamp.1.le,epoch.2⟩
    have run := composed Assembly.receiver g e {out with input := momentInput g j e t} init
      ((j.center_sees same.symm).trans home) valid reading
      (fun _ => ⟨t,stamp.1,epoch.1,rfl⟩)
    refine ⟨⟨_,run⟩,fun _ => ⟨t,stamp.1,stamp.2,valid,?_⟩⟩
    obtain ⟨_,_,_,_,eq,_,result,_⟩ := run
    exact (congrArg j.U.L.det result).trans eq
  obtain ⟨_,_,_,_,_,out,wired,home,valid⟩ := realDecision g e init clear
  exact ⟨⟨out,composed Assembly.receiver g e out init home valid wired.2.1
    (fun bad => (w bad).elim)⟩,fun bad => (w bad).elim⟩

theorem nextWindow (init : j.startBirth) (h : Window g j)
    (paid : repairReads g j) (ok : checkedAbove g j) : seen g (j.riseAfter ok) := by
  intro x lo hi life u v low high a b
  obtain ⟨e,rfl,rfl,rfl,wide⟩ := testedTask g j init ok life low high a b
  rcases e.splitWork with dry|wet
  · exact (visibleRun g j init h e dry).2 wide
  exact paid ok e.x lo hi life e rfl low high wet wide

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
