module

public import Gacs.Paper.Frontier.ReceiptSpoolRoute

/-! §§18–20.7, VERIFIER #4309. Positive physical subtarget of Spool.Agreement, also consumed at two independently chosen matching times by Frontier.commonLatch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Loading Loading.Post Caller.Field Reserve Reserve.Mouth

namespace Spool
set_option maxRecDepth 3200

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

/-- The actual zero observation need only be invisible. -/
def zeroWord : j.U.S :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util (fun _ _ => false)

/-- No proposed observation date is needed. The occupied adjacency latch
is read only if the resulting letter is visible. -/
def Sent (hi cut : Time) (n : ℕ) (d : Bool) (w : j.U.S) :=
  (∃ start finish head beginAt anchor ink,
    Passage (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) (!d) n
      start finish head beginAt anchor cut ink ∧
    Preserve.Exact (s:=j.s) (Ribbon.receiver305 g).scale ink ∧
    Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util ink = w ∧
    (seenLetter j.U.L w →
      ∀ p, (Post.memory j e.x (controlPitch j p) (seedAt j.s e.u)).latch.receiving = true)) ∨
  (Preserve.Silent g j e hi cut d ∧ w = zeroWord g j)

def Matches (t : Time) (d : Bool) (w : j.U.S) :=
  let x := momentInput g j e t
  (j.paints (x.side d) w ∧ x.adjacent d = true) ∨
  (¬seenLetter j.U.L w ∧ ¬seenLetter j.U.L (x.side d))

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

