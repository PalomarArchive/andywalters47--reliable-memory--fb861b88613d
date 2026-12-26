module

public import Gacs.Paper.Frontier.DuetStamp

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

theorem Column.beforeRead {h : Fin 6} {k : Fin 3} (c : Column e s i) (lane : Bool)
    (start : Beat e s i (cycleAt j.s h) u) (stop : Beat e s i (readAge j.s h k) v) :
    Serving.plane j e.x v i (Slot.box Slot.util lane) =
      Serving.plane j e.x u i (Slot.box Slot.util lane) := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have bound : readAge j.s h k ≤ Legal.ballot j.s h := by
    have p := between (Ribbon.receiver305 g) j h k
    have later : writeAge j.s h k ≤ Legal.stored j.s h k := by
      unfold Legal.stored pulseStart Pulse.endAge;omega
    exact le_trans (p.2.1.trans p.2.2.1)
      (later.trans (storedBy (Ribbon.receiver305 g) j h k).2)
  refine c.spare h lane start stop (by simp only [readAge,startRead];omega) le_rfl
    (bound.trans (endBounds j.s h room).2.1.le) (by decide) (by decide) (fun _ => bound) ?_
  intro q impossible
  unfold Slot.util Slot.check at impossible
  omega


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

