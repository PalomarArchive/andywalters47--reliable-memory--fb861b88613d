module

public import Gacs.Paper.Frontier.ReceiptCause
public import Gacs.Paper.Frontier.WorkBandDoor

/-! §19.4. A closed gate determines the latch at every first-Compute observation and at both subsequent adjacency pins. If an old call is already pending across the closure, its old latch has to agree. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
variable {both : Bool}
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
section
variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

variable {v : Time} (gate : Gate j o lo hi i v)

include b on gate
end

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {v : Time} (gate : Gate j o lo hi i v)

include b on gate
end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

