module

public import Gacs.Paper.Time19.LocalShield

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

open Stage.Pending WorkBand.Cycle

theorem between (g : Goal) {j : Stage (installed g) g.val} (e : j.Task)
    (init : j.startBirth) (live : Occupied g e) :
    ∃ t ∈ Set.Ioo e.u e.v, ¬j.belowAt e.x (j.s.Q/2) t := by
  have room := Assembly.receiver.room g
  have endAt := liveTerminal g e init live
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover room init)
  have paid : 0 < Nineteen.lookback j.s := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have here := Twenty.captured_first j.gridline safe e.openAt e.event
  have cap := Twenty.captured_final j.gridline safe e.openAt e.event (z:=e.v)
    ⟨le_rfl,lt_add_of_pos_right _ (by positivity),endAt,fun _ h k => (h.not_ge k).elim⟩
  have order := e.event.2.2.1.1
  have stop : e.v ≤ e.u+2*j.s.next.high :=
    e.event.2.2.2.trans (add_le_add_left (Twenty.first j.r j.h e.event).1 _)
  have link := covers_end j.gridline here order.le stop
    (fun _ p => (beforeNext j e p).symm ▸ e.event.2.1) endAt
  obtain ⟨t,l,r,_,_,_,old⟩ := another_capture j.gridline here cap order link.2.2.2
  refine ⟨t,⟨l,r⟩,?_⟩
  change 4*j.s.U ≤ 4*(stateRow j.r j.h e.x t (j.s.Q/2)).age.val + 3*j.s.Q at old
  unfold belowAt
  omega


theorem dryStrip : DryStrip := by
  intro g j e init fresh live ok
  have room := Assembly.receiver.room g
  have entry := funded e init (room_of_width j.s room)
  have localTest := localShield g e fresh entry ok
  have dry : j.rimClear e.x (seedAt j.s e.u) e.v :=
    fun y d t l r => localTest y d t (le_self_add.trans l.le) r
  have safe : j.pitchGuard e.x (seedAt j.s e.u) e.v :=
    fun i on t d => localTest _ (j.rim_self on) t d.1 d.2
  refine ⟨entry,dry,safe,?_⟩
  let a := seedAt j.s e.u
  have big := room_of_width j.s room
  have open₀ : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover room init)
  have mark := Twenty.captured_first j.gridline open₀ e.openAt e.event
  have start := seed_date entry
  change a+2*j.s.high = e.u at start
  have before : a ≤ e.u := le_self_add.trans start.le
  have one : a+j.s.high ≤ e.u :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans start.le
  have endAt := e.event.2.2.1.1.le
  have young (w : Time) (d : w ∈ Set.Icc a e.u) :=
    mark.2.1 w d.2 (start.ge.trans (add_le_add_left d.1 _))
  have first (w : Time) (d : w ∈ Set.Icc a e.u) : j.openAge e.x (j.s.Q/2) w := by
    have age : 4*(stateRow j.r j.h e.x w (j.s.Q/2)).age.val ≤ 3*j.s.Q :=
      (young _ d).2
    have long : 400000000*j.s.Q ≤ j.s.U := fresh_charge big
    have size := (stages j.s).1
    unfold openAge
    omega
  have width := (stages j.s).1
  have strip (v : Time) (upper : v ≤ e.v)
      (cold : ∀ w ∈ Set.Ico a v, j.belowAt e.x (j.s.Q/2) w) :
      j.RimStrip e.x a v (j.s.Q/2) :=
    ⟨Gap15.affordable big,⟨by omega,by omega⟩,
      fun y loc t l h => dry y loc t l (h.trans upper),
      fun i on t pos => safe i on t ⟨pos.1,pos.2.trans upper⟩,
      fun t hit early => (young _ ⟨hit.1,early.le.trans start.le⟩).1,cold⟩
  have high : ∃ t ∈ Set.Icc a e.v, ¬j.belowAt e.x (j.s.Q/2) t := by
    by_contra! no
    obtain ⟨w,pos,old⟩ := between g e init live
    exact old (no w ⟨before.trans pos.1.le,pos.2.le⟩)
  obtain ⟨t,l,r,old,cold⟩ := j.find_high (first a ⟨le_rfl,before⟩) high
  have date : e.u ≤ t := le_of_not_gt fun h => old (first t ⟨l.le,h.le⟩).early
  have path := strip t r cold
  exact ⟨t,⟨path,big,lowRow.opening (young _ ⟨le_rfl,before⟩).2,one.trans date,old⟩,
    ⟨before,date⟩,path.reached (one.trans date) (first _ ⟨le_self_add,one⟩) old,r⟩


end
end Gacs.Paper.Frontier.Time19
