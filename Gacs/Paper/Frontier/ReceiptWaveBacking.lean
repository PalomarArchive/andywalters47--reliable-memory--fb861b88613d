module

public import Gacs.Paper.Frontier.ReceiptWaveHead

/-! §18.1. An interior first post has a valid forward neighbor throughout its first early read. A counterfeit matching label there would have had to cross from the just-blank prefix strictly before this post. -/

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

variable (q : Quiet a j loc k f lo seed hi)
include q

variable (launch : Opened a j loc k f lo seed hi i w)
include launch

theorem label : ∃ z, sentAt a j loc k f i w = some z ∧ ownLabel j.s k i z := by
  obtain ⟨u,date,read,_,sent⟩ := launch.issued
  obtain ⟨_,place,_⟩ := postSite (f:=f) a j q.line launch.active date.1 launch.paid read
  exact ⟨_,sent,emitted launch.active place⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

