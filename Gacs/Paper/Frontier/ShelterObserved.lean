module

public import Gacs.Paper.Frontier.ShelterFetch

/-! Read exactly each used register at the actual beginning
of the corresponding program job. Neither the vote nor the
registers can be chosen after reading their contents. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Caller.Field Live.Parity.Height Live.Recover
namespace Record
variable (p : Record e r) {n : ℕ} {y : Fin 3}

theorem snapSide (d : Bool) :
    Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (Slot.retrieved d)
      (fun i => (Post.memory j e.x i (clip g e (p.notice d i))).narrow) = p.seen d := by
  let A := Ribbon.receiver305 g
  unfold seen
  apply Ribbon.shifted
  apply Post.packed (s:=j.s) (t:=Slot.retrieved d) (u:=Slot.retrieved d) A.scale
  intro i lane bit
  have on := Post.fits A.scale bit
  have ok := p.onTime (i:=i) (y:=column d) on le_rfl (jobSpan A j r (column d)).2.1
  have start : e.u ≤ p.notice d i := p.within.1.trans ok.date.1
  have stop : p.notice d i ≤ e.v := ok.date.2.trans p.within.2.2
  have own : Live.Parity.Pulse.own (Slot.box (Slot.retrieved d) lane) := by
    cases d
    · exact railOwned 0 lane
    exact railOwned 2 lane
  rw [clip,max_eq_right start,min_eq_right stop,Serving.snap,ite_eq_left own]
  rfl

end Record

theorem readInputs : InboxGoal := by
  intro g j e run init other p w r
  refine ⟨fun i on _ _ l h => p.onTime on l h,fun d => p.snapSide d,?_⟩
  exact actualTags g e run init other p.notice

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
