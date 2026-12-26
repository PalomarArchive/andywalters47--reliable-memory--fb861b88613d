module

public import Gacs.Paper.Frontier.ReceiptRenewListen
public import Gacs.Paper.Frontier.CallerReady

/-! §§13.3,19.4 and 19.12. On a continuing cold column the young ages carry a listening latch even when the first observation of the column is inside a previous dwell. There is no synchronization assumption. -/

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

def awake (x : j.L.S) :=
  let age := (j.cell x).2.core.val.age.val
  age < Live.margin j.s → age < j.s.U-1 → Listening (Bank x).latch age

end Reopen

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

