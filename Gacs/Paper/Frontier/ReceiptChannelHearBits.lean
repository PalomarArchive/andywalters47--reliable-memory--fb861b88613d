module

public import Gacs.Paper.Frontier.ReceiptChannelHearFlag

/-! §§18–19.4. The actual narrow Utility move and later latch reuse keep each stable donor bit, independently of initial and in-flight data. -/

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
  (serv : Service a j r o i lo base endAt n h ink)
  (last : endAt ≤ hi) (young : heightAt j o i endAt < j.s.compute)

include serv

include strip on last young

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
