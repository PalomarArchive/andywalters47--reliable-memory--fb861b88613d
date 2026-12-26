module

public import Gacs.Paper.Frontier.ReceiptInside

/-! §18.1. An occupied receiving lane holds while its onward hop is vacant. An empty lane can import a stamp addressed to it or a later pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail
variable {loc : ℕ → ℤ} {i n : ℕ} {seed : Time}

variable {z : Live.Stamp} {m : ℕ} (line : File a j loc k lo hi)
    (on : i+1 < j.s.Q) (low : lo ≤ u) (high : t ≤ hi)
include line on low high

theorem deliveredInside (read : PhysicalRead j.A (loc (i+1)) u t)
    (target : (z.target:ℤ) = Live.Mail.place j.s k (i+1:ℕ))
    (old : landedAt a j loc k f i u = some z) :
    addressed j.s .guarded (sight a j (loc (i+1)) u) k f =
      some (z,some (!k),Live.track k true f) := by
  have seen := sights a j (line.members _ on) (line.members i (by omega))
    (previousSite a j line on) low high read
  have inc := (incomingInside a j line on low high read).trans old
  have edge : facing j.s (sight a j (loc (i+1)) u) (!k) = .same := by
    unfold facing Live.edge
    rw [seen.live,seen.neighbor,seen.sender,seen.there]
    have l : Live.Mail.place j.s k ((i:ℤ)+1)+dir (!k) = Live.Mail.place j.s k i := by
      rw [Live.Mail.sweep]
      cases k <;> simp [dir]
    simp [l]
  have bank : (Live.incoming j.s (sight a j (loc (i+1)) u) k true f).bank =
      Live.track k true f := by
    unfold Live.incoming
    dsimp only
    rw [←facing,edge];rfl
  simp [Live.addressed,show (Reading.guarded == Reading.literal) = false by rfl,inc,bank,seen.atHome,
    seen.sender,target]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
