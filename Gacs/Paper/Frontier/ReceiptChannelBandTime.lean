module

public import Gacs.Paper.Frontier.ReceiptChannelBandState

/-! §19.4. Real dwell price for a gap through which the old lease cannot expire. Include delayed observations in the changing portion of the contact. -/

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
variable {finish : Time}
variable (strip : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (passage : Guard a j r o i lo hi base finish endAt h)
  (last : endAt ≤ hi) (young : heightAt j o i endAt < j.s.compute)

include passage

include strip on last

theorem younger (large : 1024 ≤ j.s.plan.K) (time : u ∈ Set.Icc base endAt) :
    heightAt j o i endAt < heightAt j o i u + Live.quiet j.s := by
  have p := Reserve.pay strip on passage.start (time.1.trans time.2) last passage.price
  have monotone := strip.strip.monotone on passage.start time.1 (time.2.trans last)
  change heightAt j o i base ≤ heightAt j o i u at monotone
  have cost : 1024*j.s.Q ≤ Live.margin j.s := Nat.mul_le_mul_right _ large
  have := (stages j.s).1
  unfold Live.quiet
  omega

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
