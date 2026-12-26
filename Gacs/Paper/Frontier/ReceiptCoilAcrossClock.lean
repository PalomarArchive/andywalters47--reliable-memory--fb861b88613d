module

public import Gacs.Paper.Frontier.ReceiptCoilAcrossOpen

/-! §19.4. The paid terminal margin covers the real split budget and a new service interval without interpreting the coarse newRange as a young clock. -/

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
variable {high atCut : Time}
local notation "bound" => splitEnd j.s high
local notation "mother" => (Nineteen.place j.s src sn)

theorem frontOld (flow : RouteOpen a j r .age lo hi start)
    (left : D ≤ h) (right : h < q)
    (body : j.BodyStrip src s₀ hi sp) (warm : EarlyStrip.margin j s₀ ≤ lo)
    (on : sn < j.s.Q) (loc : cells h = mother)
    (cut : label hi + j.s.Q = j.s.growing) (date : hi = due) (size : 1024 ≤ j.s.plan.K) :
    j.s.process < label start + Live.margin j.s := by
  have before : start ≤ hi := le_self_add.trans date.ge
  have boundAge := donorPrice flow.route left right body warm on loc
    (le_self_add.trans flow.first) before date.le
  have cost : 1024*j.s.Q ≤ Live.margin j.s := Nat.mul_le_mul_right _ size
  have width := (stages j.s).1
  have latest := (stages j.s).2.2.2.1
  omega

theorem leaseRoom (s : Level) (size : 2^37 ≤ s.plan.K)
    (split : high ≤ reportsBy s start+20000*(s.Q:Time)*s.high)
    (tail : endAt ≤ splitEnd s high+700000000000*(s.Q:Time)*s.high) :
    endAt ≤ start+spanCost s := by
  have big : 137438953472*s.Q ≤ Live.margin s :=
    Nat.mul_le_mul_right _ ((by decide : 137438953472 ≤ 2^37).trans size)
  have width := (stages s).1
  have charge : 38500*s.Q+20000*s.Q+(splitSpan s+1000000000008)+700000000000*s.Q ≤ 20*Live.margin s := by
    unfold splitSpan
    omega
  have factor := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr charge)
    (zero_le : (0:Time) ≤ s.high)
  refine tail.trans ?_
  unfold splitEnd
  refine (add_le_add_left (add_le_add_left split _) _).trans ?_
  refine le_trans ?_ (add_le_add_right factor start)
  unfold reportsBy
  push_cast
  exact le_of_eq (by ring)


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
