module

public import Gacs.Paper.Frontier.ReceiptCoilLamp

/-! §18.4. The local two-Q age lease protects exactly the acknowledged nonfinal stamp at the leading member. -/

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
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => Channel.row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.parcel j.s false

variable (path : Channel.Route a j r f lo hi) (on : r.inside j.s i)
  (low : lo ≤ u) (high : t ≤ hi) (d : PhysicalRead j.A (r.site i) u t)
  (ok : Valid a j r f u) (price : Price a j r f lo hi)
include path on low high d ok price

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
