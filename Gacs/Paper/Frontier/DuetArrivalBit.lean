module

public import Gacs.Paper.Frontier.DuetEarly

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
set_option exponentiation.threshold 6000
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

/-- Between the capture and first Legalize pass, the ordinary
physical updates of a member leave the utility register untouched. -/
theorem arrivalBit : ArrivalBitGoal := by
  intro g j o u v i bit uv on run band
  let A := Ribbon.receiver305 g
  let x := point j o i
  let idx := Slot.box Slot.util bit
  let read := Caller.Field.pin A j idx
  have low : idx < 8 := by cases bit <;> decide
  have small : idx < Live.Ribbon.count := low.trans_le (by decide)
  obtain ⟨l⟩ := PairGrid.build j.ground.regular.finite x x uv
  have each (n : ℕ) (bound : n ≤ l.n) :
      read (j.h x (l.date n)) = read (j.h x u) := by
    induction n with
    | zero => rw [l.first]
    | succ n ih =>
      have prev := Nat.le_of_succ_le bound
      refine Eq.trans ?_ (ih prev)
      by_cases same : j.h x (l.date (n+1)) = j.h x (l.date n)
      · exact congrArg read same
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) l run bound same
      have held : j.h x w = j.h x (l.date n) := eq
      have left := (l.point prev).1
      have right := (l.point prev).2.1
      have earlier : l.date n < v := (l.strict _ _ (Nat.lt_succ_self _) bound).trans_le
        (l.point bound).2.1
      obtain ⟨early,site⟩ := band _ ⟨left,earlier⟩
      have cool : heightAt j o i (l.date n) + 1 < j.s.process := by
        have room := Assembly.receiver.room g
        have fee : 400000000 ≤ j.s.plan.R := (show 400000000 ≤ Lift21.wideEnough by decide).trans room
        have := (interval j.s 0 fee).2.2.1
        simp only [resetAge,Wave.origin,Fin.val_zero,zero_mul,add_zero] at this
        unfold enter at early
        omega
      have live : (j.cell (j.h x (l.date n))).2.kind = .member :=
        run.live _ ⟨left,right⟩
      have kept : (j.cell (j.h x (l.date (n+1)))).2.kind = .member :=
        run.live _ ⟨(l.point bound).1,(l.point bound).2.1⟩
      have off : (A.frame.cell j.n (j.h x w)).2.core.val.age.val ≠ j.s.U-1 := by
        rw [held]
        have := (stages j.s).2
        change heightAt j o i (l.date n) ≠ j.s.U-1
        omega
      obtain ⟨aux,adv,⟨head,old⟩,bits⟩ := Caller.Field.fullStep (n:=j.n) A act.called
        (show (j.cell (j.h x (l.date (n+1)))).2.kind.live by rw [kept];decide) off
      let z := Caller.Field.sampleAt A j o i w
      have face : z.center.head = Live.face (j.cell (j.h x (l.date n))).2
          (Caller.bank A.frame j.n (j.h x (l.date n))).fresh := by
        rw [← held];exact head
      have sameMem : z.center.old = Caller.bank A.frame j.n (j.h x (l.date n)) := by
        rw [← held];exact old
      have now : z.center.head.age = heightAt j o i (l.date n) := by rw [face];rfl
      have pos : z.center.head.addr = i := by rw [face];exact site
      have mem : z.center.head.member = true := by rw [face];exact decide_eq_true live
      by_cases bound : j.s.compute ≤ z.center.head.age
      · have reply := Legal.assigned (k:=idx) (s:=j.s) z adv aux mem bound
          (by rw [now];exact cool) (Or.inl (low.trans (by decide))) (cmd:=.keep) (by
            rw [now,pos]
            apply Legal.setsOfSilent
            change silentAt Receiver.program ((localVisit j.s i).compute
              (Live.clock j.s (heightAt j o i (l.date n)))) idx
            exact Legal.entrySilent _ _ (now ▸ bound) early (by omega))
        rw [sameMem] at reply
        exact (bits idx small).trans reply
      have idle : Systematic.Rest.idleAge j.s z.center.head.age := .inl (lt_of_not_ge bound)
      have reply := Live.Caller.idle (same:=false) ⟨.guarded,305,aux⟩ rfl mem idle
        (le_trans (show Live.calendarFee 305 ≤ 400000000 by decide)
          ((show 400000000 ≤ Lift21.wideEnough by decide).trans (Assembly.receiver.room g)))
        Receiver.program false adv idx (by cases bit <;> decide)
      refine (bits idx small).trans (reply.trans ?_)
      change Live.Caller.copyLane z (Live.Caller.route j.s z) (Slot.box Slot.util bit) = _
      rw [Live.Caller.keep _ _ _ (by cases bit <;> decide) (Live.Caller.cleanUtil _ _ bit),sameMem]
      rfl
  have good := each _ le_rfl
  rw [l.last] at good
  exact good

#print axioms arrivalBit

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

