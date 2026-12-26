module

public import Vote.Join

/-! CLAUDE_1, 22 December 2026. The lab's ChargeCopy for a general recovery window. -/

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

/-- A local read before departure and any number of repeated copies
reach the same marked or buffer bit. No other Process pitch is used. -/
theorem copyLocal (p : Path h i u) (low : age e i u < j.s.process)
    (begin : u ≤ t) (last : t < h.summit)
    (reach : Banks.duplex j.s r ≤ age e i t) (high : age e i t ≤ Crossing.tallyAt j.s)
    (draw : Bool) (final : draw = false → r = 2) (reader : draw = true → age e i t < Banks.leave j.s r)
    (ready : ∀ v ∈ Set.Ico u t, j.s.process ≤ age e i v →
      (mem e i v).narrow (Slot.box (Banks.origin draw) bit) = value) :
    (mem e i t).narrow (Slot.box (Banks.localTo draw) bit) = value := by
  have bound := Banks.sequence j.s r
  have after := (Banks.distance j.s r).2.1
  refine p.advance begin last
    (fun d x => Banks.duplex j.s r ≤ d → x.narrow (Slot.box (Banks.localTo draw) bit) = value)
    (fun impossible => ((low.trans_le (bound.active.trans after.le)).not_ge impossible).elim) ?_ reach
  intro v dv d y _ up move earlier late
  have endAge := p.mono v t dv.1 dv.2.le last.le
  rcases lt_or_ge (age e i v) (Banks.duplex j.s r) with due|past
  · have since : Banks.enter j.s r + (Banks.visit j.s 0).gap ≤ age e i v := by
      have := bound.copying
      omega
    exact (move.pasted bit draw since due).trans (ready v dv
      (bound.active.trans (bound.inTime.trans ((Nat.le_add_right _ _).trans since))))
  exact (move.afterPaste bit draw p.on (picked g).scale past (endAge.trans high)
    final (fun k => endAge.trans_lt (reader k))).trans (earlier past)

theorem Joined.marked (both : Joined h i bit value m u)
    (seen : Reading h t) : (mem e i t).narrow (Slot.box markedSlot bit) = value := by
  have start := (both.early 2).trans ((h.process 2).order.trans seen.past)
  have a := seen.available both.path.on
  have reached := ((Banks.distance j.s 2).2.2.trans (Banks.sequence j.s 2).endTime).trans a.1
  refine copyLocal (bit:=bit) both.path both.day start.le seen.until reached a.2 false
    (fun _ => rfl) (fun q => by contradiction) ?_
  intro v bv low
  have atV := both.atTime bv.1 (bv.2.trans seen.until)
  exact atV.held low ((both.path.mono _ _ bv.1 bv.2.le seen.until.le).trans a.2)


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
