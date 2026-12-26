module

public import Gacs.Paper.Frontier.ReceiptWaveQuiet

/-! §18.1. In a finite sending prefix the first newly occupied register is at its forward end. Its tag is the authentic locally emitted label at a preceding read, without any global synchrony assumption. -/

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

structure Opened (loc : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo seed hi : Time) (i : ℕ) (w : Time) : Prop where
  active : i < j.s.Q
  began : seed < w
  paid : w ≤ hi
  prior : ∀ n ≤ i, ∀ t ∈ Set.Ico lo w, sentAt a j loc k f n t = none
  step : switch j.h (loc i) w
  issued : ∃ u ∈ Set.Ico lo w, PhysicalRead j.A (loc i) u w ∧
    Live.Mail.release j.s (sight a j (loc i) u) k f = true ∧
    sentAt a j loc k f i w = some (Live.issued (sight a j (loc i) u).center.here f)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

