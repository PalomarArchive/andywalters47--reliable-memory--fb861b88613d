module

public import Gacs.Paper.Frontier.ReceiptLatch

/-! §19.4. Discarded after a real stop forces a low information bit even from arbitrary earlier traffic. No assumption on the absent side, its packet coherence, or the other latch is needed. -/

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
def cleanStop (s : Level) (d : Bool) (z : Latch) (x : Bool) :=
  z.receiving = false → covered s d z = false → x = false

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {v : Time} {d : Bool}
include b on
end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

