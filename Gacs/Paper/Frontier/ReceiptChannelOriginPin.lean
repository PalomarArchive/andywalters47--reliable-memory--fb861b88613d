module

public import Gacs.Paper.Frontier.ReceiptChannelLanding

/-! §§18–19.4. VERIFIER #4309 positive physical provenance target for Frontier.commonLatch. -/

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
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field)
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s
open Reserve.Bus

/-- Strengthen a fresh launch by requiring no *same* older home stamp in
the dwell containing that issue. Older stamps with other ages and arbitrary
old wire bits and latch records are allowed. -/
def Novel (w : Time) (p : Token) :=
  Fresh a j r f w p ∧ ∀ v, w < v + j.s.high → v < w → L v p.home ≠ some p

/-- For a wire bit we require the genuine unmasked old port, even on
the inter-colony hop. Other fields need only the stamp geometry.
Price all occupied physical columns in the pre-Process range. -/
structure Connected (lo hi : Time) : Prop where
  read : ∀ h, sites h → (r.L:ℤ) < h → ∀ v ∈ Set.Icc lo hi,
    (Caller.Field.readAt a j (cells h) v).side (!k) = j.h (cells (h-1)) v
  early : ∀ h, sites h → ∀ v ∈ Set.Icc lo hi, ageAt j (cells h) v < j.s.process

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
