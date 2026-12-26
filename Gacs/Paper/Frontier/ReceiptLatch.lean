module

public import Gacs.Paper.Frontier.ReceiptInterval

/-! §19.4. From any consistent old receipt through the actual stop. This allows stale scratch when the old port is unmarked. Each attempted age arrival while listening needs a companion utility arrival, with no common phase premise. -/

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
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {early late v : Time} {start : ℕ} {d : Bool}

def paired (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (d : Bool) (v : Time) :=
  ∀ ⦃w u t⦄, Read j o lo hi i w u t → t ≤ v → twin j.s (port j o i u) d

def content (s : Level) (d bit : Bool) (m : Memory) :=
  evidence s d m.latch (m.narrow (Slot.box (Slot.retrieved d) false)) bit

include b on

end

variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

variable {early late v : Time} {start : ℕ} {d : Bool}

include b on

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

