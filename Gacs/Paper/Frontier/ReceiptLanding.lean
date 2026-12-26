module

public import Gacs.Paper.Frontier.ReceiptLast

/-! §§18–19.4. Every chosen neighbor operand names one old visible stamped register with the receiving pitch as target. Its pairing to an origin in the right work period remains a separate obligation. -/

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

variable {tag : Bool → Source} {d : Bool}

def rail (j : Stage D δ) (o : ℤ) (i : ℕ) (u : Time) (d l : Bool) :=
  ((port j o i u).side d).old.narrow (Slot.box (Slot.link (!d) l false) false)

include b on
end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

