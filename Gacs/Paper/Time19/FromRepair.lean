module

public import Gacs.Paper.Time19.StormBody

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
theorem repair : RepairGoal := by
  intro service g j e init _fresh live hit
  obtain ⟨k,p⟩ := crossingBridge g e init service
  obtain ⟨dry,safe⟩ := stormShield hit
  have room := room_of_width j.s (Assembly.receiver.room g)
  have size := spare j.s room
  have budget := ageBudget e room
  have young := p.young hit init
  have start : j.openAge e.x (j.s.Q/2) (afterStorm e) := by
    have long : 400000000*j.s.Q ≤ j.s.U := fresh_charge room
    change 4*(stateRow j.r j.h e.x (afterStorm e) (j.s.Q/2)).age.val ≤ _ at young
    unfold Stage.openAge
    omega
  obtain ⟨v,valid,mem,high⟩ :
      ∃ v ∈ Set.Ioo e.u e.v, members j.r j.h e.x v ∧ highRow j.r j.h e.x v := by
    have visible : protectedReads j.r j.h := fun _ _ =>
      Nineteen.transparent j.r j.h j.gridline j.ground.regular
        (j.guarded_handover (Assembly.receiver.room g) init)
    have pos : 0 < (Nineteen.lookback j.s:Time) := by
      have := (stages j.s).1
      have := (scales_pos j.s.plan.large j.s.n).2.2
      unfold Nineteen.lookback
      positivity
    have final := liveTerminal g e init live
    have first := Twenty.captured_first j.gridline visible e.openAt e.event
    have cap := Twenty.captured_final j.gridline visible e.openAt e.event (z:=e.v)
      ⟨le_rfl,lt_add_of_pos_right _ pos,final,fun _ h q => (h.not_ge q).elim⟩
    have order := e.event.2.2.1.1
    have stop : e.v ≤ e.u+2*j.s.next.high :=
      e.event.2.2.2.trans (add_le_add_left (Twenty.first j.r j.h e.event).1 _)
    have link := covers_end j.gridline first order.le stop
      (fun _ h => (Cycle.beforeNext j e h).symm ▸ e.event.2.1) final
    obtain ⟨v,l,r,_,_,member,high⟩ := another_capture j.gridline first cap order link.2.2.2
    exact ⟨v,⟨l,r⟩,member,high⟩

  have paid : e.u+j.s.next.low ≤ v := by
    by_contra! early
    exact p.core.late mem high (p.before v ⟨valid.1.le,early⟩).below
  have old : ¬j.belowAt e.x (j.s.Q/2) v := by
    change 4*j.s.U ≤ 4*(stateRow j.r j.h e.x v (j.s.Q/2)).age.val + 3*j.s.Q at high
    unfold belowAt
    omega
  have stamp : ∃ t ∈ Set.Icc (afterStorm e) e.v, ¬j.belowAt e.x (j.s.Q/2) t :=
    ⟨v,⟨le_self_add.trans (budget.le.trans paid),valid.2.le⟩,old⟩
  obtain ⟨t,l,r,hot,cold⟩ := j.find_high start stamp
  have wait : e.u+j.s.next.low ≤ t :=
    le_of_not_gt fun h => hot (p.safeCenter hit l.le h)
  have strip : j.RimStrip e.x (afterStorm e) t (j.s.Q/2) :=
    ⟨Gap15.affordable room,⟨by omega,by omega⟩,
      fun y near u first last => dry y near u first (last.trans r),
      fun i on u d => safe i on u ⟨d.1,d.2.trans r⟩,
      fun _ d early => p.body hit d.1 (early.trans budget).le,cold⟩
  exact ⟨t,strip,dry,safe,young,(startBudget e room).trans wait,wait,hot,r⟩

end
end Gacs.Paper.Frontier.Time19
