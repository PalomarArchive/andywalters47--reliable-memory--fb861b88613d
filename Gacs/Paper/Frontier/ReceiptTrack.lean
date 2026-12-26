module

public import Gacs.Paper.Frontier.ReceiptBand

/-! §19.4. Compute the final sources from the actual sequence of guarded latch observations. A carry refers only to the low-row bank. A transfer names its read date, which may precede the low row when a call was already pending. -/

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

namespace Post

inductive Source where
  | carry
  | erase (read : Time)
  | port (read : Time) (whereFrom : Ref)

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
include b on

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

