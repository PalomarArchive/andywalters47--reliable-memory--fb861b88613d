module

public import Gacs.Paper.Frontier.ReceiptEarlyRun
public import Gacs.Paper.Frontier.ReceiptEarly

/-! §§10.16,18,20. A member life one floor up supplies its own anchor. The read test narrows to clear work below or a single island, on the very same path. Reliability below is explicit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post

variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)
  (e : j.Task) {hi t : Time}

open SelfOrg
variable {x : ℤ} {lo w : Time}

abbrev checkedAbove := reliable (Assembly.receiver.design goal).orbit j.trial (j.n+1) j.w

def upstairs (ok : checkedAbove goal j) : Stage (Assembly.receiver.design goal) goal.val :=
  ⟨j.trial,j.n+1,j.w,j.start,ok⟩

theorem historyAbove (ok : checkedAbove goal j) :
    (upstairs goal j ok).h = decoded j.r j.h := rfl

variable (init : j.startBirth) (ok : checkedAbove goal j)
    (life : MemberRun (upstairs goal j ok).A x lo hi)

include init life

theorem testedTask (left : lo ≤ w) (right : t ≤ hi) (start : switch (upstairs goal j ok).h x w)
    (later : Seven.nextSwitch (upstairs goal j ok).h x w t) :
    ∃ e : j.Task, e.x = x ∧ e.u = w ∧ e.v = t ∧ Twenty.guarded j.r j.h x e.a true := by
  have active := life.run.occupied _ left (later.1.le.trans right)
  have test := life.tests _ ⟨left.trans later.1.le,right⟩
  obtain ⟨b,atLeft,pair⟩ := Fourteen.anchor life.ground.tests life.ground.regular.right
    life.ground.regular.finite start later active (arm_self _ test)
  have arm := test b (atLeft.trans later.1.le) pair.2.2.2
  have clear := arm_direct _ (arm_self _ test) b (atLeft.trans later.1.le) pair.2.2.2
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room goal) init)
  have span : Twenty.paired j.r j.h x b w t := pair
  have direct : Twenty.guarded j.r j.h x b false := clear
  have entry := Twenty.snapshot j.r j.h j.gridline safe direct span
  exact ⟨⟨x,b,w,t,direct,span,entry⟩,rfl,rfl,rfl,arm⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

