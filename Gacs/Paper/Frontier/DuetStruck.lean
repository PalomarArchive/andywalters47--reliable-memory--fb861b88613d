module

public import Gacs.Paper.Frontier.DuetTally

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

theorem Column.latched (c : Column e s i) (p : Record e r) (ok : fitsSix e s r p) (lane : Bool) :
    ∃ t, Beat e s i (leave j.s 5) t ∧
      Serving.snap j e.x p.dates (jobBegin j.s r 1) i (Slot.box Slot.util lane) =
      Serving.plane j e.x t i (Slot.box Slot.util lane) := by
  have eq : leave j.s 5 = Warp.ready (localVisit j.s 0) := by
    simp only [leave,cycleAt,enter,Warp.ready,show (5 : Fin 6).val = 5 from rfl]
    change j.s.compute + Eval.unit j.s + 5*(localVisit j.s 0).legalPeriod +
      (localVisit j.s 0).legalPeriod = j.s.compute + (Eval.unit j.s + 6*(localVisit j.s 0).legalPeriod)
    omega
  rw [eq]
  obtain ⟨date,_,ready,last⟩ := reading p 1 c.on
  have latest := ok.2.2.1.trans_lt (s.compute r).right.hi
  have start := p.within.1.trans date.1
  have finish := date.2.trans_lt latest
  have le : enter j.s ≤ Warp.ready (localVisit j.s 0) := by
    rw [← eq]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨t,beat⟩ := c.crossing ⟨start,finish⟩ le ready
  have hold := beat.before c le ⟨start,finish⟩ ready
  have inside : Pulse.own (Slot.box Slot.util lane) := Or.inl (railLow (by decide : Slot.util < 30) lane)
  refine ⟨t,beat,?_⟩
  rw [Serving.snap,ite_eq_left inside]
  refine retained 1 lane hold c.on (c.run.1.during beat.date.1 hold finish.le) ?_
  intro w atW
  have current : w ∈ Set.Ico e.u s.summit :=
    ⟨beat.date.1.trans atW.1,atW.2.trans_lt finish⟩
  have bottom := c.mono beat.date (le.trans_eq beat.age.symm) atW.1 current.2.le
  have hot := beat.age.ge.trans bottom
  have top := c.mono current (le.trans hot) atW.2 finish.le
  exact ⟨hot,lt_of_le_of_lt (Nat.add_le_add_right top _) last,c.position current⟩

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

