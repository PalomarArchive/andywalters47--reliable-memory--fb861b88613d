module

public import Gacs.Paper.Frontier.ReceiptCoilPassHold

/-! §19.4. Two different true observations restart the lease even if the initial saved value is stale and happens to match one. Final acceptance uses the same pre-step snapshot as the stop test. -/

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

namespace Trace
theorem retained
    (fresh : Lease j.s (admissible j (cells h) start hi) (moment endAt) faceK none (mem endAt).latch)
    (listen : (mem endAt).latch.receiving = true) :
    moment endAt < ((mem endAt).latch.port faceK).atAge+Live.quiet j.s ∧
    (Live.stop j.s .guarded (moment endAt) (mem endAt).latch = true →
      ∃ m ∈ Set.Icc start hi,
        ((Post.frozen j.s (moment endAt) (mem endAt).latch).port faceK).age =
          some (label m) ∧ Live.safe j.s (some (label m)) = true) := by
  obtain ⟨hit,saved,lease⟩ := fresh listen
  have paid := lease.resolve_right (fun e => by rw [←e] at hit;contradiction)
  refine ⟨paid,fun close => ?_⟩
  have ok := (Post.stampedBounds close).2 faceK
  have eq : (Post.frozen j.s (moment endAt) (mem endAt).latch).port faceK =
      (mem endAt).latch.port faceK := by
    simp [Post.frozen,Live.candidate,Live.stale,paid.not_ge]
  rw [eq] at ok ⊢
  cases stored : ((mem endAt).latch.port faceK).age with
  | none => rw [stored] at hit;contradiction
  | some z =>
    rw [stored] at ok
    rcases (saved z stored).1 with no|⟨m,valid,present⟩
    · unfold Channel.outside at no
      simp [Live.safe] at ok
      omega
    exact ⟨m,valid,congrArg some present,present ▸ ok⟩

end Trace

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
