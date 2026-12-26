module

public import Gacs.Paper.Frontier.ReceiptCoilPassAllow

/-! §19.4. A full twenty margins in physical upper dwells still pay for less than one quiet lease on a covered receiver. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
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
local notation "codeAt" => r.ink j.s

variable {start z m v d₀ d₁ s₀ : Time} {h dst src : ℤ} {sn dn sp dp : ℕ}
local notation "H" => j.s.high
local notation "D" => (r.L:ℤ)
local notation "due" => reportsBy j.s start
local notation "paidAt" => rolling j.s start
variable {endAt y₀ : Time} {α β : ℕ}
local notation "moment" => heightAt j dst dn
local notation "port" => Post.port j dst dn
local notation "mem" => Post.memory j dst dn
local notation "post" => Post.Read j dst d₀ d₁ dn
local notation "label" => ageAt j (cells h)
local notation "faceK" => (!r.k)

def spanCost (s : Level) := ((20*Live.margin s:ℕ):Time)*s.high
structure ClockSlice {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (r : Line) (dst : ℤ) (dn dp : ℕ)
    (d₀ d₁ start hi endAt : Time) : Prop where
  stretch : Hearing j dst d₀ d₁ dp
  inside : dn < j.s.Q
  warm : EarlyStrip.margin j d₀ ≤ start
  last : endAt ≤ d₁
  early : heightAt j dst dn endAt < j.s.compute
  size : 1024 ≤ j.s.plan.K
  armed : 1024 ≤ j.s.plan.K → 4*j.s.Q+5642 < heightAt j dst dn start
  price : endAt ≤ start+spanCost j.s
  tail : Channel.Tail a j dst dn d₀ d₁ hi endAt (!r.k)

namespace Trace
variable (clock : ClockSlice a j r dst dn dp d₀ d₁ start hi endAt)
include clock

theorem timely (time : u ∈ Set.Icc start endAt) :
    moment endAt < moment u + Live.quiet j.s := by
  have paid := Reserve.pay (n:=20*Live.margin j.s) clock.stretch clock.inside clock.warm
    (time.1.trans time.2) clock.last clock.price
  have monotone := clock.stretch.strip.monotone clock.inside clock.warm time.1
    (time.2.trans clock.last)
  change moment start ≤ moment u at monotone
  have cost : 1024*j.s.Q ≤ Live.margin j.s := Nat.mul_le_mul_right _ clock.size
  have := (stages j.s).1
  unfold Live.quiet
  omega

end Trace

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
