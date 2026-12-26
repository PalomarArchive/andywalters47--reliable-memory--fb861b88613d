module

public import Gacs.Paper.Frontier.DuetCutGoal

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
theorem firstRecord (s : Six.Schedule (completed e).window)
    (zero : ¬risk (completed e).window (s.ca 0) (s.cb 0)) :
    ∃ z : Record e 0, fitsSix e s 0 z := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have band := s.compute 0
  obtain ⟨strip,_,clear⟩ := Gate.sound s.above room band.left band.right band.order zero
  obtain ⟨passage,edge⟩ := Interval.launch (o:=e.x) room s.above.core
    band.left.age band.right.age band.order strip
  obtain ⟨p,cut⟩ := Interval.intervalPass (o:=e.x) passage edge
  exact ⟨⟨⟨s.pivot,s.above.core,s.ca 0,s.cb 0,
    ⟨band.left.lo.le,band.order,band.right.hi.le.trans s.above.date.2⟩,
    band.left.age,band.right.age,p,cut,clear⟩⟩,rfl,rfl,rfl,zero⟩

def ready (z : Record e 0) (i : ℕ) :=
  z.dates i (Warp.ready (localVisit j.s 0))

theorem reserve (z : Record e 0) :
    Serving.Deck j e.x z.a z.b z.i (enter j.s) ∧
    Serving.Bounded j e.x z.a z.b z.dates (enter j.s) (Warp.ready (localVisit j.s 0)) := by
  have h : WorkBand.threshold j.s 0 = enter j.s := by
    simp [WorkBand.threshold,Wave.origin,enter]
  refine ⟨h ▸ z.deck,⟨?_⟩⟩
  intro x on n l r
  exact z.complete.cut x on _ (h.le.trans l) (r.trans (Legal.dates j.s 0 z.deck.room).2.2.1.le)

theorem beginAt (z : Record e 0) (site : i < j.s.Q) :
    ready z i ∈ Set.Icc z.a z.b ∧ j.pinTime z.a Twelve.reach ≤ ready z i ∧
    heightAt j e.x i (ready z i) = Warp.ready (localVisit j.s 0) := by
  obtain ⟨deck,pass⟩ := reserve z
  have dates := Legal.dates j.s 0 deck.room
  have small : enter j.s ≤ Warp.ready (localVisit j.s 0) :=
    (show enter j.s ≤ cycleAt j.s 0 + (localVisit j.s 0).legalPeriod by
      unfold cycleAt;omega).trans dates.2.1
  obtain ⟨atTime,clock,_⟩ := pass.cut i site _ small le_rfl
  refine ⟨atTime,?_,clock⟩
  have warm := deck.heated site atTime.1 atTime.2 (small.trans_eq clock.symm)
  refine le_trans ?_ warm.le
  rw [Stage.pin_cost]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

