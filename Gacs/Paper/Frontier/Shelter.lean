module

public import Gacs.Paper.Frontier.ShelterCalls

/-! A physical Eval segment suffices for both consumers of the
island. For the wider guard we change only the representation of
the received ports to the actual neighbourhood at their common
date. Both uses keep the very same strip and conclusion at Finish. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Stage.Pending Loading Loading.Post
set_option maxRecDepth 4100
set_option maxHeartbeats 2400000
variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)

theorem certified : Target := by
  intro g j e w init clock boot all paid done receipt
  let out := report g e w
  obtain ⟨home,clean,heard,steps,service,effect⟩ := localWork g e w init boot all paid
  have five : Five Assembly.receiver g e out :=
    ⟨heard,steps,service,effect,done⟩
  by_cases h : Twenty.guarded j.r j.h e.x e.a true
  · obtain ⟨t,when,agree⟩ := receipt h
    obtain ⟨ut,tv⟩ := MailTime.earlyEnough g j e clock when
    have live : t ∈ Set.Ico e.u e.v := by
      have pos := (limits j.s.next).2.2.1
      exact ⟨ut.le,(lt_add_of_pos_right _ (by positivity : 0 < j.s.next.low/4)).trans_le tv⟩
    let y := MailTime.momentInput g j e t
    have hy : y.center = fromRow j.r j.h e.x e.u :=
      (beforeNext j e live).trans e.before.2.2
    have q := MailTime.momentClean g j e live
    have same := asSeen Assembly.receiver g e out (y:=y) agree five
    let physical := {out with input := y}
    have run := composed Assembly.receiver g e physical init hy q same
      (fun _ => ⟨t,ut,tv,rfl⟩)
    refine ⟨⟨_,run⟩,fun _ => ⟨t,when.1,when.2,q,?_⟩⟩
    exact (congrArg j.U.L.det run.2.2.2.2.2.2.1).trans run.2.2.2.2.1
  exact ⟨⟨out,composed Assembly.receiver g e out init home clean.1 five
    fun wide => (h wide).elim⟩,fun wide => (h wide).elim⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
