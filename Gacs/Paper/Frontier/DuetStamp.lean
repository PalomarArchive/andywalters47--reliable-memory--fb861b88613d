module

public import Gacs.Paper.Frontier.DuetSpare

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

/-- At the last age of a tally the actual local operation is the
majority of those three local checks, which that operation preserves. -/
theorem Column.stamp {h : Fin 6} (c : Column e s i) (lane : Bool)
    (atVote : Beat e s i (leave j.s h) t) :
    Serving.plane j e.x t i (Slot.box (bank h) lane) =
    Live.majority
      (Serving.plane j e.x t i (Slot.box (Slot.check 0) lane))
      (Serving.plane j e.x t i (Slot.box (Slot.check 1) lane))
      (Serving.plane j e.x t i (Slot.box (Slot.check 2) lane)) := by
  let A := Ribbon.receiver305 g
  let x := point j e.x i
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  obtain ⟨early,low,high⟩ := endBounds j.s h room
  obtain ⟨q,l,call,age⟩ := atVote.rose
  have date : q ∈ Set.Ico e.u s.summit := ⟨l.le,call.before.trans atVote.date.2⟩
  have live : (j.cell (j.h x q)).2.kind = .member := c.run.1.live q ⟨l.le,date.2.le⟩
  have kept : (j.cell (j.h x t)).2.kind = .member :=
    c.run.1.live t ⟨atVote.date.1,atVote.date.2.le⟩
  obtain ⟨aux,adv,⟨head,_⟩,bits⟩ := Caller.Field.fullStep (n:=j.n) A call.called
    (show (j.cell (j.h x t)).2.kind.live by rw [kept];decide)
    (c.run.2.1 q date).ne
  let z := Caller.Field.sampleAt A j e.x i q
  have face : z.center.head = Live.face (j.cell (j.h x q)).2
    (Caller.bank A.frame j.n (j.h x q)).fresh := head
  have now : z.center.head.age = heightAt j e.x i q := by rw [face];rfl
  have pos : z.center.head.addr = i := by rw [face];exact c.position date
  have due : Legal.ballot j.s h ≤ heightAt j e.x i q := by omega
  have reply (l : ℕ) (small : l < 30) (cmd : Act)
      (work : sets (tally (bank h) (Slot.check 0)) (Slot.box l lane) cmd) :
      Serving.plane j e.x t i (Slot.box l lane) =
      actBit (Live.Caller.PulseIO.operand z) (z.center.old.narrow (Slot.box l lane)) cmd := by
    have has := railLow small lane
    have step := Legal.assigned (k:=Slot.box l lane) (s:=j.s) z adv aux
      (by rw [face];exact decide_eq_true live) (by rw [now];exact early.trans due)
      (by rw [now];omega) (Or.inl has) (cmd:=cmd) (by
        rw [now,pos]
        change sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j e.x i q))) _ _
        rw [votes i room due (by omega)];exact work)
    exact (bits _ (has.trans_le (by decide))).trans step
  have read (v : Fin 3) :
      Serving.plane j e.x t i (Slot.box (Slot.check v.val) lane) =
      Live.Caller.PulseIO.operand z (none,Slot.box (Slot.check v.val) lane) := by
    have cost : Slot.check v.val < 30 := by unfold Slot.check;omega
    have small : bank h ≤ 3 := (Systematic.source_limits _).2
    rw [Live.Caller.PulseIO.ground z (Or.inl (railLow cost lane)) rfl]
    exact reply _ cost .keep (tallySpare (by unfold Slot.check;omega) lane)
  refine (reply _ (bank_small h) (Legal.choice lane) (tallyVote h lane)).trans ?_
  exact (congrArg₂ (fun x y => Live.majority x y
    (Serving.plane j e.x t i (Slot.box (Slot.check 2) lane))) (read 0) (read 1) |>.trans
    (congrArg (Live.majority _ _) (read 2))).symm


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

