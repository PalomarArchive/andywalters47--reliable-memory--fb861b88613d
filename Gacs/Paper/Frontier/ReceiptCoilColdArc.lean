module

public import Gacs.Paper.Frontier.ReceiptCoilColdPin

/-! §18.1. Provenance persists through a silent, reactivated or out-of-phase arc on stable geometry. No ordering or further acknowledgments are used after the last active observation. -/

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
local notation "front" => readyAt q z H
local notation "tracked" => Channel.Covers a j r f z endAt h

theorem RouteOpen.longEntry (flow : RouteOpen a j r f lo hi start)
    (room : start ≤ hi) : Entry a j r f lo endAt := by
  obtain ⟨s,ok,old⟩ := flow.entry
  refine ⟨s,ok,fun v y early => old v ⟨y.1,?_⟩ early⟩
  rcases early with rfl | ⟨_,near⟩
  · exact le_self_add.trans (flow.first.trans room)
  have holds : lo+H ≤ lo+2*H := by
    rw [two_mul]; exact add_le_add_right le_self_add _
  exact near.le.trans (holds.trans (flow.first.trans room))

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
