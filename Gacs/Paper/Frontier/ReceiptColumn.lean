module

public import Gacs.Paper.Frontier.ReceiptStock

/-! §§18.1–2. The old operand at every interior predecessor is recovered from its actual asynchronous history. Induct over the directed positions, not a serial simulation of a simultaneous colony switch. -/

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

variable {d l : Bool} {f : History} {v : Time}
include b

theorem predecessor (pos : i+1 < j.s.Q)
    (prior : resident j o (index j.s d i) lo v d l f) :
    behind j o lo hi v d l f (index j.s d (i+1)) := by
  intro w u t call cut first m h
  have on := within d pos
  have ok := within d (Nat.lt_of_succ_lt pos)
  have last := call.action.before.le.trans call.endAt
  have remote := b.strip.rows u ⟨first,last⟩
  have peer := observe a j b ⟨first,last⟩ remote on ok (ahead j o d pos)
  have eq := sameBand h pos (address a j b on call) peer.1
  subst m
  exact fromBank peer (prior ⟨first,call.action.before.le.trans cut⟩)

theorem noInlet
    (rear : ∀ ⦃u⦄, u ∈ Set.Icc lo v → members j.r j.h (body j o d) u) :
    behind j o lo hi v d false f (index j.s d 0) := by
  intro w u t call cut first m h
  have on := within d (by have := (stages j.s).1;omega : 0 < j.s.Q)
  have ok := within d (by have := (stages j.s).1;omega : j.s.Q-1 < j.s.Q)
  have remote := rear ⟨first,call.action.before.le.trans cut⟩
  have last := call.action.before.le.trans call.endAt
  have peer := observe a j b ⟨first,last⟩ remote on ok (across j o d)
  have no := (fromBody h (address a j b on call) peer.1).1
  contradiction

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

