module

public import Gacs.Paper.Frontier.ReceiptChannelOriginHold

/-! §18.1. A fresh wave at the last old carrier supplies the provenance of all subsequent addressed offers at the same home, even across a changed stamp. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Channel
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s
open Reserve.Bus Loading.Post
local notation "Bank" => Caller.bank a.frame j.n
variable {v T : Time} {h : ℤ}
local notation "kept" => Covers a j r f w T h
variable (path : Survey a j r f lo hi) (valid : ∀ t ∈ Set.Icc lo hi, Valid a j r f t)
    (wire : f = .util → Connected a j r lo hi)
include path valid wire

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
