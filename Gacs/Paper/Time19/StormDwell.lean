module

public import Finish.Plain
public import Finish.Opening
public import Gacs.Paper.Time19.StormBudget

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

def closedTask (e : j.Task) : j.Closed := Closed.fromPair j e.x e.a e.u e.v e.openAt e.event

structure Bridge (e : j.Task) (i : ℕ) : Prop where
  core : Core j.s i
  late : e.u+j.s.next.low ≤ e.v
  before : ∀ y ∈ Set.Ico e.u (e.u+j.s.next.low), j.beforeEnd e.x i y
  paid : ∀ y ∈ Set.Icc e.u (e.u+j.s.next.low), (closedTask e).window.costed i y
  center : MemberRun j.A (WorkBand.point j e.x i) e.u (e.u+j.s.next.low)

theorem crossingBridge (g : Goal) {j : Stage (installed g) g.val} (e : j.Task)
    (init : j.startBirth) (dispatch : Dispatch) : ∃ k, Bridge e k := by
  let q := closedTask e
  have room := room_of_width j.s (Assembly.receiver.room g)
  have safe := j.guarded_handover (Assembly.receiver.room g) init
  have service : q.window.recovery := dispatch g j init q
  have late : e.u+j.s.next.low ≤ e.v := q.paid_duration room safe service
  have visible : Twenty.protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular safe
  have first := Twenty.captured_first j.gridline visible e.openAt e.event
  obtain ⟨z,eq⟩ := q.window.window_start (q.window.opening_of_capture first)
  obtain ⟨k,site,shield⟩ := q.window.select_patch room eq.ge
  have paid {u : Time} (h : u ∈ Set.Icc e.u e.v)
      (ready : ∀ w ∈ Set.Ico e.u u, j.beforeEnd e.x k w) : q.window.costed k u := by
    apply q.window.costed_incident (Gap15.affordable room) _ site (q.window.opening_of_capture first) eq shield h
      (fun w d => (ready w d).below)
    intro w r s l hit
    exact service ⟨hit,fun t date => ready t ⟨date.1,date.2.trans_lt l⟩,.inl rfl,q.window.unspread_still rfl _,.inl rfl⟩
  have early := site.young first.2.1.now.1 first.2.1.now.2
  have small := site.space.smaller (by decide : Twelve.reach ≤ 1000000000)
  have before (y : Time) (date : y ∈ Set.Ico e.u (e.u+j.s.next.low)) :
      j.beforeEnd e.x k y := by
    by_contra high
    have last := date.2.le.trans late
    apply date.2.not_ge
    refine paid_threshold (j:=j) (x:=e.x) (i:=k) small
      (shield.sub (by decide) (le_self_add.trans eq.le) last) early ?_
      ⟨y,⟨date.1,le_rfl⟩,high⟩
    intro w d h
    have ready := paid (u:=w) ⟨d.1,d.2.trans last⟩ h
    exact ⟨ready.1.plain,ready.2.1⟩
  have cost (u : Time) (d : u ∈ Set.Icc e.u (e.u+j.s.next.low)) :=
    paid (u:=u) ⟨d.1,d.2.trans late⟩
      (fun w dw => before w ⟨dw.1,dw.2.trans_le d.2⟩)
  obtain ⟨run,_⟩ := patch_ready small
    (shield.sub (by decide) (le_self_add.trans eq.le) late)
    le_self_add (fun m h => (cost m h).1.plain)
  exact ⟨k,site,late,before,cost,run⟩

end
end Gacs.Paper.Frontier.Time19
