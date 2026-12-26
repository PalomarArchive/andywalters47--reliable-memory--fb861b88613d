module

public import Gacs.Paper.Frontier.ReceiptWaveSite

/-! §18.1. A live source fires with its own stamp exactly where the release condition requires it. In the interior an empty position in front cannot authorize a first post. -/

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

variable (line : File a j loc k lo hi) (on : i < j.s.Q)
    (low : lo ≤ u) (high : t ≤ hi) (read : PhysicalRead j.A (loc i) u t)
include line on low high read

theorem noFire (more : i+1 < j.s.Q) (ahead : sentAt a j loc k f (i+1) u = none) :
    Live.Mail.release j.s (sight a j (loc i) u) k f = false := by
  obtain ⟨_,addr,_,_⟩ := postSite (f:=f) a j line on low high read
  have diff : Live.Mail.place j.s k i ≠ Live.endAddr j.s k := by
    rw [Ne,Live.Mail.leading];omega
  rw [Live.Mail.release,afterEdge a j line more low high read,ahead,addr,beq_eq_false_iff_ne.mpr diff]
  rfl

theorem mayFire (ready :
    (i+1 = j.s.Q ∧ Live.turnFree j.s .guarded (sight a j (loc i) u) k f = true) ∨
    (i+1 < j.s.Q ∧ ∃ z, sentAt a j loc k f (i+1) u = some z ∧ ownLabel j.s k (i+1) z)) :
    Live.Mail.release j.s (sight a j (loc i) u) k f = true := by
  obtain ⟨_,addr,_,_⟩ := postSite (f:=f) a j line on low high read
  rw [Live.Mail.release,addr]
  rcases ready with h|⟨more,z,view,_,target⟩
  · rw [(Live.Mail.leading _ _ _).mpr (by omega),beq_self_eq_true,h.2];rfl
  rw [afterEdge a j line more low high read,view]
  simp [target,Live.Mail.sweep]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
