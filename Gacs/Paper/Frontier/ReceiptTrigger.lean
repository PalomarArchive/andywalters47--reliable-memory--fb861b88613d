module

public import Gacs.Paper.Frontier.ReceiptOffers

/-! §19.4. Recover the particular switch which committed the common stop from a still-listening low row. Only that switch's old candidates determine the final masks. -/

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

namespace Post
def closingRead (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (w u t : Time) :=
  Read j o lo hi i w u t ∧ (memory j o i w).latch.receiving = true ∧
    Live.stop j.s .guarded (heightAt j o i w) (memory j o i w).latch = true

def outcome (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (v : Time) (z : Latch) :=
  z.receiving = true ∨
    ((memory j o i lo).latch.receiving = false ∧ z = (memory j o i lo).latch) ∨
      ∃ w u t, closingRead j o lo hi i w u t ∧ t ≤ v ∧
        z = frozen j.s (heightAt j o i w) (memory j o i w).latch

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

variable {v : Time}
include b on

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

