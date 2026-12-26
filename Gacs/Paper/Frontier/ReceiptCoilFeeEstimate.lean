module

public import Gacs.Paper.Frontier.ReceiptCoilFeeWindow

/-! §18.4. The stored head age can trail the current member by at most one body width for the source lag and one for elapsed March. -/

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

theorem shortEstimate (body : j.BodyStrip src s₀ hi sp) (warm : EarlyStrip.margin j s₀ ≤ lo)
    (aligned : ∀ i, D ≤ i → i < q → ∃ m < j.s.Q, cells i = Nineteen.place j.s src m)
    (on : sn < j.s.Q) (loc : cells (q-1) = Nineteen.place j.s src sn)
    (left : D ≤ p.home) (right : p.home < q)
    (date : m ∈ Set.Icc lo hi) (cost : hi ≤ m+10*(j.s.Q:Time)*H)
    (stamped : p.time = ageAt j (cells p.home) m) :
    ageAt j (cells (q-1)) hi ≤ p.time + 2*j.s.Q ∧
    p.time ≤ ageAt j (cells (q-1)) hi + 2*j.s.Q := by
  obtain ⟨dn,good,here⟩ := aligned _ left right
  rw [loc,stamped,here]
  have after := warm.trans date.1
  have early := le_self_add.trans after
  have row := body.rows m ⟨early,date.2⟩
  have forward := pitch_distance (n:=j.s.Q) row.2.1 on dn good (by omega) (by omega)
  have backward := pitch_distance (n:=j.s.Q) row.2.1 good sn on (by omega) (by omega)
  have next := body.monotone on after date.2 le_rfl
  have run := body.activeFor on early date.2 le_rfl
  have used := Reserve.paid (j:=j) (n:=10*j.s.Q) run
    (fun t d => body.clearFor on (after.trans d.1) d.2) (by push_cast;exact cost)
  have := (stages j.s).1
  change 264*(stateRow j.r j.h src hi sn).age.val ≤
    264*(stateRow j.r j.h src m sn).age.val + _ + 266 at used
  change (stateRow j.r j.h src hi sn).age.val ≤ (stateRow j.r j.h src m dn).age.val + _ ∧
    (stateRow j.r j.h src m dn).age.val ≤ (stateRow j.r j.h src hi sn).age.val + _
  omega

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
