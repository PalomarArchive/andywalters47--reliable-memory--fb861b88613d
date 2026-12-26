module

public import Gacs.Paper.Frontier.ReceiptShipment

/-! §18.1. Physical propagation at one arbitrary pitch over a whole prefatory interval. Only the stamp on this lane is constrained at the low row. The first call can have started earlier. -/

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
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {d l : Bool} {f : History} {v : Time}

theorem earlier (span : ReceiverSpan j o lo hi pivot both) (ok : i < j.s.Q)
    (e : lo ≤ w) (h : w ≤ v) (stop : v ≤ hi) (small : heightAt j o i v < j.s.compute) :
    heightAt j o i w < j.s.compute := by
  by_contra! high
  have hot := span.heated ok e (h.trans stop) high
  exact small.not_ge (high.trans (span.strip.monotone ok hot.le h stop))

include b on
end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

