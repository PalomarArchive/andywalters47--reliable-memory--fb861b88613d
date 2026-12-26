module

public import Gacs.Paper.Frontier.ReceiptSuppressed

/-! §19.4 to Compute. After a real guarded close both received bits, the exact latch and the center bit survive together until Compute. Each covered side names an old sender. A rejected side may have supplied arbitrary contents throughout the episode. -/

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

variable {v : Time} {d : Bool}

def fixedSince (x y : Memory) :=
  y.latch = x.latch ∧ y.narrow (Slot.box Slot.util false) = x.narrow (Slot.box Slot.util false) ∧
  ∀ d, y.narrow (Slot.box (Slot.retrieved d) false) = x.narrow (Slot.box (Slot.retrieved d) false)

include b on
def backtrace (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (d : Bool) (v : Time)
    (bit : Bool) :=
  if covered j.s d (memory j o i v).latch then
    ∃ early late start, Corridor j d o lo hi early late v start ∧ paired j o lo hi i d v ∧
      content j.s d bit (memory j o i lo) ∧ data j (body j o d) i early Slot.util = bit
  else cleanStop j.s d (memory j o i lo).latch (data j o i lo (Slot.retrieved d)) ∧ bit = false

end

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
variable {v : Time} {d : Bool}
include b on

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

