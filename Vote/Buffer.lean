module

public import Vote.Original
public import Vote.Retain

/-! CLAUDE_1, 22 December 2026. The lab's ChargeBuffer for a general recovery window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}


open Banks.Patch
variable {h : Plan e} {i : ℕ} {u t v : Time} {bit value : Bool} {m : Fin 3}

open Live.Desk
variable {z₀ : Ten.Input j.U.S} {p : Banks.Place j.s} {d : Banks.Digit j.s (picked g).degree}

/-- A risk on Process excludes all earlier Compute risks on this one
schedule. Trace the actual retained draw to the lit read at this pitch. -/
theorem buffered (dry : ¬risk e (h.ca 2) (h.cb 2))
    (paid : Holds h (Banks.column p d))
    (both : Joined h (Banks.column p d) (Banks.upper p) value m u)
    (ok : liveBank h k) :
    trace h k 0 (Banks.column p d) (Slot.box Slot.buffer (Banks.upper p)) =
      Banks.atBit (picked g) j p d (drawCode h) := by
  obtain ⟨t,path,earlier,drawn,bit⟩ := draws dry paid
  let i := Banks.column p d
  let l := Banks.lit j.s k
  let v := Caller.Field.moment (picked g) j e.y (h.pa k) (h.pb k) i l
  have z := lateZone h ok
  have due := Banks.sequence j.s k
  have bill := Banks.finished (picked g) j k
  have low : Six.active j.s k ≤ l := due.copying.le.trans bill.1
  have high : l < Banks.leave j.s k := by
    have f := due.haveRead
    have c := due.waiting
    have cost := due.pay
    have r := due.write
    unfold l Banks.lit;omega
  have q := (Banks.Patch.ticks (picked g) j z).cut i path.on l low high.le
  have date : v ∈ Set.Icc (h.pa k) (h.pb k) := q.1
  have stamp : age e i v = l := q.2.1
  have pin : Loading.Serving.plane j e.y v i (Slot.box Slot.buffer (Banks.upper p)) =
      trace h k 0 i (Slot.box Slot.buffer (Banks.upper p)) :=
    (Banks.rowOn (picked g) j (o:=e.y) (lo:=h.pa k) (hi:=h.pb k) (i:=i) (d:=l)
      (Banks.store Slot.buffer (Or.inl (by decide)) (Banks.upper p))).symm
  have before : age e i t < j.s.process := by
    change age e i t = _ at drawn
    have a := (Banks.paid j.s (funded j) none).2
    have b := due.pos
    omega
  have last := date.2.trans_lt (h.process k).exit.hi
  have limit := stamp.le.trans (high.le.trans (due.endTime.trans due.combine))
  refine pin.symm.trans (Eq.trans ?_ bit)
  refine copyLocal (bit:=Banks.upper p) path before ((earlier k).le.trans date.1)
    last (r:=k) (bill.1.trans_eq stamp.symm) limit true (fun q => by contradiction)
    (fun _ => stamp.trans_lt high) ?_
  intro y by' _
  exact holdDraw both path drawn by'.1 (by'.2.trans last)
    ((path.mono _ _ by'.1 by'.2.le last.le).trans limit)


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
