module

public import Gacs.Paper.Frontier.ReceiptCut
public import Gacs.Paper.Frontier.WorkBandPacked
public import Gacs.Paper.Uniform.LiveStep23
public import Gacs.Paper.S17.ClockRead

/-! §18.1. Every real switch into an occupied cell writes the paced rack exactly: the
new lanes are the writeback of the lane step at the row the switch read. Finish is
included. There is no hypothesis on phases, rests, neighbours or their contents. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Rack23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Caller Caller.Field
open Gacs.Paper.Uniform.Live.Desk.Wave.Line23
set_option maxRecDepth 4600
set_option maxHeartbeats 400000

theorem rack_eq (s : Level) (aux : ℕ) (v : Ten.Input View) (crossing adv same : Bool) :
    (issueWith Live.Recover.Receiver.program s ⟨.guarded,305,aux⟩ v crossing adv same).mail.rack =
      Deck23.rack s v same := by
  have e : (rawIssue Live.Recover.Receiver.program s ⟨.guarded,305,aux⟩ v crossing adv same).mail.rack =
      Deck23.rack s v same := by
    dsimp only [rawIssue]
    rw [ite_eq_left (show (Reading.guarded == Reading.guarded) = true from rfl)]
  exact e

theorem none_dated (s : Level) (k l : Bool) (f : Live.Field) :
    Dated s (({} : Memory).rack k l f) := by
  intro z h; cases h

/-- A stored memory never holds a date too wide for its field. -/
theorem bank_dated (P : Tower) (n : ℕ) (z : (P.floor n).S) (k l : Bool) (f : Live.Field) :
    Dated (P.lev n) ((Caller.bank P n z).rack k l f) := by
  cases n with
  | zero =>
    rw [Caller.bank]
    split
    · exact none_dated _ _ _ _
    exact dated_of _ _ (stored_ok P.low _ _ _ _ _)
  | succ n =>
    let x := Seventeen.Turn.Powered.view (s:=P.lev n) (a:=P.slots n) (fun _ => z) 0
    exact dated_of _ _ (stored_ok (P.lev (n+1)) (panel .center x) (Live.Access.inner .center x) _ _ _)

/-- The same for the card of a neighbour, shown or not. -/
theorem side_dated (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (d k l : Bool) (f : Live.Field) :
    Dated (P.lev n) (((Caller.Field.portsAt P n q).side d).old.rack k l f) := by
  cases n with
  | zero =>
    change Dated P.low ((if _ then _ else ({} : Memory)).rack k l f)
    split
    · exact dated_of _ _ (stored_ok P.low _ _ _ _ _)
    exact none_dated _ _ _ _
  | succ n =>
    change Dated (P.lev (n+1)) ((if _ then _ else ({} : Memory)).rack k l f)
    split
    · exact dated_of _ _ (stored_ok (P.lev (n+1)) _ _ _ _ _)
    exact none_dated _ _ _ _

/-- One guarded call, stored and reloaded. -/
theorem local_rack {s : Level} (v : Ten.Input View) (k l : Bool) (f : Live.Field)
    (aux : ℕ) (crossing adv same : Bool) (p : Panel)
    (young : v.center.head.age < s.U)
    (own : ∀ l f, Dated s (v.center.old.rack k l f))
    (up : ∀ l f, Dated s ((v.side (!k)).old.rack k l f)) :
    wipeOne f ((Store.load s p (Store.store s (issueWith Live.Recover.Receiver.program s
      ⟨.guarded,305,aux⟩ v crossing adv same).mail)).rack k l f) =
      Pace23.writeback (Pace23.atLevel s) (wipeView (Live.ports v View.card)) k l
        (Pace23.step (Pace23.atLevel s) (wipeView (Live.ports v View.card)) k l) f := by
  have ok := written_ok (s:=s) (Live.ports v View.card) k l young own up f
    (Sign23.bit s (Live.ports v View.card) same k l)
  have e : (issueWith Live.Recover.Receiver.program s ⟨.guarded,305,aux⟩ v crossing adv same).mail.rack k l f =
      Sign23.stampIt (Sign23.bit s (Live.ports v View.card) same k l) f
        (Pace23.writeback (Pace23.atLevel s) (Live.ports v View.card) k l
          (Pace23.step (Pace23.atLevel s) (Live.ports v View.card) k l) f) := by
    rw [rack_eq]; rfl
  rw [Store.stamp _ _ _ _ _ _ (by rw [e]; exact ok),e]
  exact writeback_wipe (Live.ports v View.card) k l s f _

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x : ℤ} {u t : Time}

/-- The row a switch read. -/
def rowAt (x : ℤ) (t : Time) :=
  Live.ports (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x t)) View.card

theorem rackAt (P : Tower) (n : ℕ) (q : Ten.Input (P.floor n).S) (y : (P.floor n).S)
    (step : MailTime.seamMemory P n q y) (k l : Bool) (f : Live.Field) :
    wipeOne f ((Caller.bank P n y).rack k l f) =
      Pace23.writeback (Pace23.atLevel (P.lev n)) (wipeView (Live.ports (Caller.Field.portsAt P n q) View.card)) k l
        (Pace23.step (Pace23.atLevel (P.lev n)) (wipeView (Live.ports (Caller.Field.portsAt P n q) View.card)) k l) f := by
  obtain ⟨⟨head,old⟩,aux,crossing,adv,same,p,h⟩ := step
  refine (congrArg (fun m : Memory => wipeOne f (m.rack k l f)) h).trans ?_
  refine local_rack (s:=P.lev n) (Caller.Field.portsAt P n q) k l f aux crossing adv same p ?_ ?_ (fun l f => side_dated P n q (!k) k l f)
  · exact (congrArg Face.age head).trans_lt (P.cell n q.center).2.core.val.age.isLt
  exact fun l f => (congrArg (fun m : Memory => Dated (P.lev n) (m.rack k l f)) old).mpr (bank_dated P n _ k l f)

theorem rackStep (call : PhysicalRead j.A x u t)
    (live : (a.frame.cell j.n (j.h x t)).2.kind.live) (k l : Bool) (f : Live.Field) :
    wipeOne f ((Caller.bank a.frame j.n (j.h x t)).rack k l f) =
      Pace23.writeback (Pace23.atLevel (a.frame.lev j.n)) (wipeView (rowAt a j x u)) k l
        (Pace23.step (Pace23.atLevel (a.frame.lev j.n)) (wipeView (rowAt a j x u)) k l) f := by
  exact rackAt a.frame j.n _ _ (MailTime.readStep (n:=j.n) a call.called live) k l f

#print axioms rackStep
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Rack23
