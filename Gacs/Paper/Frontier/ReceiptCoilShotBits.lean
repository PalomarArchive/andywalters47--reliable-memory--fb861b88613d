module

public import Gacs.Paper.Frontier.ReceiptCoilShotFlag

/-! §§18.1,19.4. Both selected narrow utility bits were occupied by the same issuer letter on one real observation. -/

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
variable {cut : Time}
local notation "Probed" => Supply a j r src dst h sp sn dn s₀ lo start hi
local notation "board" => Caller.bank a.frame j.n
local notation "bankAt" => fun m => board (j.h (cells h) m)

variable (data : Supply a j r src dst h sp sn dn s₀ lo start hi)
  (size : 1024 ≤ j.s.plan.K) (strip : Stretch j dst d₀ d₁ dp) (on : dn < j.s.Q)
  (warm : EarlyStrip.margin j d₀ ≤ start) (last : hi ≤ d₁)
  (young : heightAt j dst dn hi < j.s.compute)

namespace Supply
include data strip on warm last young

end Supply

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
