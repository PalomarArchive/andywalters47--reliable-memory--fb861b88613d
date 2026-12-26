module

public import Gacs.Paper.Frontier.ReceiptCoilFeeEstimate

/-! §18.4. Evaluate the test on the current physical row. Only strictly earlier calls buy that row. An earlier crossing read retains its head through the opening, so it cannot see a stamp. -/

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
variable {book : Time → Sheet}
local notation "selling" => Sender (busy j.A) cells (Channel.tap a j r f) lo hi D q book
local notation "kept" => Channel.Covers a j r f w hi h

theorem earlierEntry (entry : Entry a j r f lo hi) (last : u ≤ hi) : Entry a j r f lo u := by
  obtain ⟨tag,well,old⟩ := entry
  exact ⟨tag,well,fun t d => old t ⟨d.1,d.2.trans last⟩⟩

theorem earlierWire (wire : Channel.Connected a j r lo hi) (last : u ≤ hi) :
    Channel.Connected a j r lo u :=
  ⟨fun i on left t d => wire.read i on left t ⟨d.1,d.2.trans last⟩,
   fun i on t d => wire.early i on t ⟨d.1,d.2.trans last⟩⟩

theorem prefixPay (price : Price a j r f lo z) (blank : L z (q-1) = none)
    (low : lo ≤ u) (past : u ≤ z) (call : PhysicalRead j.A (cells (q-1)) u t)
    (seen : L u (q-1) = some p) (different : p.home ≠ D)
    (rear : L u (q-1-1)=none) (ack : L u (q-1+1)=some p) :
    ageAt j (cells (q-1)) u < j.s.growing ∧
    ageAt j (cells (q-1)) u ≤ p.time+2*j.s.Q ∧ p.time ≤ ageAt j (cells (q-1)) u+2*j.s.Q := by
  rcases le_or_gt t z with early|after
  · exact price u t low early call p seen different rear ack
  have eq : L z (q-1) = L u (q-1) := congrArg (Channel.tap a j r f _) (call.held z past after)
  rw [blank,seen] at eq
  contradiction

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

