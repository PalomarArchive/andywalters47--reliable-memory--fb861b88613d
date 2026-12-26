module

public import Gacs.Paper.Frontier.ReceiptWaveSource

/-! §18.1. All first source stamps in at most 2Q upper dwells, in the actual orientation. Every response has a predecessor at a strictly earlier call. Conditions use the two sender ends, the pre-start silence, and the member and early-read windows, without assuming any subsequent delivery. -/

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

variable (act : Active a j loc k f lo seed hi)
include act

theorem beforePrior (left : Opened a j loc k f lo seed hi i u)
    (right : Opened a j loc k f lo seed hi (i+1) t) : t < u := by
  by_contra! over
  obtain ⟨v,now,read,fire,_⟩ := left.issued
  have off := right.prior _ le_rfl _ ⟨now.1,now.2.trans_le over⟩
  have invalid := noFire a j act.line left.active now.1 left.paid read right.active off
  rw [invalid] at fire;contradiction

def due (s : Level) (seed : Time) (i : ℕ) :=
  seed + ((s.Q-i:ℕ):Time)*(2*s.high)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

