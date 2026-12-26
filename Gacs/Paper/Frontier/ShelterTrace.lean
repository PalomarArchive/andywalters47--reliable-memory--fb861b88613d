module

public import Gacs.Paper.Frontier.WorkBandAllJobsRetire
public import Gacs.Paper.Frontier.ShelterTraceGoal

/-! The high row gives an ascent without assuming a new decoded
switch. A healthy execution through the actual decision never
produces the first kind of split vote. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Stage Stage.Pending Stage.Ballot Loading _root_.Gacs.Paper.Frontier.WorkBand.Cycle
set_option maxRecDepth 3800
set_option maxHeartbeats 1000000


theorem earned : TraceFilterGoal := by
  intro g j e test
  obtain ⟨rem,w,v,d,first,guard,why⟩ := (named_cases g j e).mp test
  refine ⟨rem,w,v,d,first,guard,?_⟩
  rcases why with ⟨late,a,b,p,hit⟩|⟨early,h,hit⟩
  · have big : 400000000 ≤ j.s.plan.R :=
      (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
    obtain ⟨q,site,origin,start,finish,ready⟩ := Shelter.repeated e big d late p
    refine .inl ⟨late,a,b,p,hit,q,site,origin,start,finish,
      (fun recover => Shelter.launched q big (ready recover)),?_⟩
    rintro _ _ ⟨i,coin,center,hold⟩
    rw [site,finish] at hold
    exact Caller.failedStep (Ribbon.receiver305 g) j e p.repeated i center coin hold
  refine .inr ⟨early,?_,hit⟩
  cases h with
  | first t dis _ =>
    have start := (d.settled_before first _ ⟨le_rfl,le_self_add.trans (seed_date first).le⟩).2
    have pass : Stretch j e.y (seedAt j.s w) t (j.s.Q/2) :=
      ⟨(e.body (Stage.paid (Assembly.receiver.room g) j) dis.2.1.1.2).localize,
        room_of_width _ (Assembly.receiver.room g),start.opening,Ballot.lead_time dis.2.1.2.1,dis.2.1.2.2⟩
    exact (trueRetirement (Ribbon.receiver305 g) j pass dis.2.2).elim
  | divide b u a t k jump close dry how late core run src branch =>
    exact .divide b u a t k jump close dry how late core run src branch
  | terminal t b u danger => exact .terminal t b u danger

#print axioms earned

end
end Gacs.Paper.Frontier.WorkBand

