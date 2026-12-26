module

public import Gacs.Paper.Frontier.ReceiptRenewColumn
public import Gacs.Paper.Frontier.CallerClipRail
public import Gacs.Paper.Frontier.ReceiptReserveMouthSpan

/-! §§19.4–5,19.12. The actual next capture on an unbroken surviving Finish strip has an open latch and early timer bounds on every pitch, from the beginning of the capture's two-dwell window. Old latches may be arbitrary before Finish. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot

open Live.Desk Loading Caller
namespace Reopen
open scoped Control
variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
  {x o : ℤ} {u w t lo hi b : Time} {i k : ℕ}
local notation "Bank" => Caller.bank a.frame j.n

open Stage.Pending

def PreparedAt (j : Stage a.design δ) (o : ℤ) (t : Time) :=
  ∀ i < j.s.Q, Listening (Post.memory j o i t).latch (3*j.s.Q)

end Reopen

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

