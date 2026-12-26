module

public import Gacs.Paper.Frontier.ReceiptChannelHearBits

/-! §19.4. Deadline admissibility and transfer at the particular physical stopping call. Other receiver phases are unconstrained. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Live.Mail Live.Mail.Drain ClearLine
open Loading Loading.Post Reserve Reserve.Mouth Caller.Field
namespace Channel
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {o h : ℤ} {i n pivot : ℕ} {lo hi w v t u y cut base endAt : Time}
  {d : Bool} {p : Token} {ink : Ribbon.Ink}
local notation "q" => r.q j.s
local notation "site" => r.site
local notation "k" => r.k
local notation "Bank" => Caller.bank a.frame j.n
local notation "X" => sight a j

variable (strip : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (offered : Offers a j o i lo hi cut n d ink)

include strip on offered

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
