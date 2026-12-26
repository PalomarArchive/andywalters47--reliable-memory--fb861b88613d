module

public import Gacs.Paper.Frontier.ReceiptHold
public import Gacs.Paper.Frontier.WorkBandAtCompute

/-! §19.4. Both register lanes freeze at the actual stop. The first call at Compute sees those same bits, even if the stop occurs between the last two local reads. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


variable {v : Time} {d lane : Bool}

def digit (j : Stage D δ) (o : ℤ) (i : ℕ) (t : Time) (d lane : Bool) :=
  (memory j o i t).narrow (Slot.box (Slot.retrieved d) lane)

include b on
end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading
