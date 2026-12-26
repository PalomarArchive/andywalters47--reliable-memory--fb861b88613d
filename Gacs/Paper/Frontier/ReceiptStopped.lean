module

public import Gacs.Paper.Frontier.ReceiptAll
public import Gacs.Paper.Frontier.ReceiptBothLanes

/-! §§18–19. An observation at each closed local latch suffices on the used coordinates. Interleaved samples may differ, and the code need not be pristine. Only a visible side needs its adjacency contact. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    {o : ℤ} {lo hi : Time} {pivot : ℕ} (b : Stretch j o lo hi pivot) {d : Bool}

def stopped (j : Stage a.design δ) (o : ℤ) (lo hi : Time) (d : Bool)
    (ink : Ribbon.Ink) :=
  ∀ i lane, uses j.s i lane → ∃ v, Gate j o lo hi i v ∧
    Loading.Post.digit j o i v d lane = ink i (Slot.box Slot.util lane)

def tagged (j : Stage a.design δ) (o : ℤ) (lo hi : Time) (d adj : Bool) :=
  tagGroup j o lo hi d adj

include b
end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

