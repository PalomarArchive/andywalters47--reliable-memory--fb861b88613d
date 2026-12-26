module

public import Gacs.Paper.Frontier.ReceiptCoilCut

/-! §18.4. Proof ranks are used only for provenance. At the actual output the witness is an old read of the donor's ordinary stamp and both wire bits. -/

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
def Traced {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (f : Live.Field)
    (s : Time → Sheet) (z T t : Time) (i : ℤ) :=
  ∀ p, Channel.row a j r f t i=some p → i < r.q j.s+p.home →
    (s t).rate i ≤ (s z).rate (r.q j.s-1) →
    Channel.Covers a j r f z T p.home i (j.h (r.site i) t)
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
local notation "codeAt" => r.ink j.s

variable {v z T : Time} {s : Time → Sheet}
local notation "D" => (r.L:ℤ)
local notation "A" => busy j.A
local notation "F" => Channel.tap a j r f
local notation "base" => Sheet.rate (s z) (q-1)
local notation "kept" => Channel.Covers a j r f z T
local notation "hitAt" => Traced a j r f s z T
variable (path : Channel.Route a j r f lo hi) (price : Price a j r f lo hi)
  (entry : Entry a j r f lo hi) (wire : f = .util → Channel.Connected a j r lo hi)
  (road : Relay (busy j.A) r.site (Channel.tap a j r f) lo hi r.L (r.q j.s) s)
  (date : lo+j.s.high ≤ z) (free : Channel.row a j r f z (r.q j.s-1)=none) (last : T ≤ hi)
include path price entry wire road date free last

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

