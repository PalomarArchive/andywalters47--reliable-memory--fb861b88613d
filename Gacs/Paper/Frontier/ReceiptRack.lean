module

public import Gacs.Paper.Frontier.ReceiptSignals
public import Gacs.Paper.Frontier.ReceiptMark
public import Gacs.Paper.Frontier.ReceiptCut
public import Gacs.Paper.Uniform.LiveFenceStore

/-! §§18.1,19.3. The literal receiver's entire old rack and a packed output stamp on a physical member call, including a sender at Finish. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

/-- This is the actual order seen at the given read, without a synchronized tape. -/
def sight (x : ℤ) (t : Time) :=
  Live.ports (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x t)) View.card

def box (z : j.L.S) := (Caller.bank a.frame j.n z).rack

theorem oldRack (call : PhysicalRead j.A x u t) (active : Seventeen.member j.A x t) :
    (sight a j x u).center.mail = box a j (j.h x u) ∧
    (sight a j x u).center.here = Live.face (j.cell (j.h x u)).2
      (Caller.bank a.frame j.n (j.h x u)).fresh := by
  have kept : (a.frame.cell j.n (j.h x t)).2.kind = .member := active
  obtain ⟨⟨head,old⟩,_⟩ := readStep (n:=j.n) a call.called
    (show (a.frame.cell j.n (j.h x t)).2.kind.live by rw [kept];decide)
  exact ⟨congrArg Memory.rack old,head⟩

theorem baseQuick (r : MemberRun j.A x lo hi) (atZero : j.n = 0) : Quick j.A x lo hi := by
  apply bottom r j.gridline
  change (Eleven.upper a.layout.R j.n:Time) = 1
  rw [atZero,Eleven.upper,Nat.cast_one]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
