module

public import Gacs.Paper.Frontier.ReceiptCoilPairOrder

/-! §§18.1–19.4. At most one of three hotter commitments can be the arbitrary terminal label already present at the common initial cut. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => Channel.row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s

variable {x z v y₀ : Time} {h : ℤ}
local notation "H" => j.s.high
local notation "D" => (r.L:ℤ)
local notation "firstDate" => levelAt j.s q z
local notation "riseAt" => raisedAt j.s x
local notation "endDate" => ticket j.s q x
local notation "age" => ageAt j (cells h)
variable (b : Span a j r f lo hi z h)
include b

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
