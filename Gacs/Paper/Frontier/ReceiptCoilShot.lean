module

public import Gacs.Paper.Frontier.ReceiptCoilShotBits

/-! §19.4. On the actual closing read the fresh age defeats expiry and the newborn mask. The physical output is exactly the two old utility bits unless the held Doomed flag erases them. -/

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

theorem masked {s : Level} {n x : ℕ} {z : Latch} {d : Bool}
    (stop : Live.stop s .guarded n z = true) (age : (z.port d).age = some x)
    (paid : n < (z.port d).atAge + Live.quiet s) :
    Live.safe s (some x) = true ∧ (Post.frozen s n z).port d = z.port d ∧
      Post.covered s d (Post.frozen s n z) = !(z.port d).doomed := by
  have same : (Post.frozen s n z).port d = z.port d := by
    simp [Post.frozen,Live.candidate,Live.stale,paid.not_ge]
  have safe := (Post.stampedBounds stop).2 d
  rw [same,age] at safe
  have above : Live.margin s < x ∧ x + Live.margin s ≤ s.process := of_decide_eq_true safe
  exact ⟨safe,same,by simp [Post.covered,same,Live.mask,age,above.1.le.not_gt]⟩

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
