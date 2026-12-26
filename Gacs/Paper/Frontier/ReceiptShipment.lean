module

public import Gacs.Paper.Frontier.ReceiptLabel
public import Gacs.Paper.Frontier.ReceiptHome

/-! §18.1. Installed-program handoff from a real physical read to a newly stored, dated bit. Both the register and the packed label come from that read. -/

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

variable {d l : Bool} {f : History}
variable (call : Read j o lo hi i w u t)
include b on call

theorem address : (port j o i u).center.head.addr = i := by
  rw [(stale a j b on call).2]
  exact Caller.pitch a j (b.strip.rows w ⟨call.start,call.before.le.trans call.endAt⟩) on

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

