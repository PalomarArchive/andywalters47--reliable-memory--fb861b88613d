module

public import Gacs.Paper.Frontier.ReceiptBridge

/-! §§18–19.4. A guarded receipt uses the low-row utility at its exact target. The timing premise ends at the physical source read, before both colonies leave the pre-computation interval. -/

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

/-- Information on the sending row, specified without a terminal latch value. -/
def posted (j : Stage D δ) (x : ℤ) (lo : Time) : History :=
  fun i _ bit => bit = data j x i lo Slot.util

structure Corridor (j : Stage D δ) (d : Bool) (o : ℤ) (lo hi : Time)
    (early late v : Time) (start : ℕ) : Prop where
  send : Stretch j (body j o d) early late start
  link : early ≤ lo
  openSend : v ≤ late
  openRecv : v ≤ hi
  sending : ∀ i, i < j.s.Q → heightAt j (body j o d) i v < j.s.compute
  receiving : ∀ i, i < j.s.Q → heightAt j o i v < j.s.compute
  oldSend : Stock j (body j o d) early d false (posted j (body j o d) early)
  oldRecv : Stock j o lo d true (posted j (body j o d) early)
  rear : behind j (body j o d) early late v d false (posted j (body j o d) early)
    (index j.s d 0)

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {d l : Bool} {early late v : Time} {start : ℕ} {p : Ref} {z : Live.Stamp}
include b

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

