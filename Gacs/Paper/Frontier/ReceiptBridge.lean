module

public import Gacs.Paper.Frontier.ReceiptColumn

/-! §18.1–2. A word in service at the true sending edge feeds the first receiving register. The sender and the receiver need not reach Compute together. -/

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

variable {d : Bool} {f : History} {v : Time}
include b

theorem boundary {m : Bool} (on : i = index j.s d 0)
    (call : Read j o lo hi i w u t) (first : lo ≤ u)
    (neighbor : members j.r j.h (body j o d) u)
    (outgoing : carries j.s f d false (memory j (body j o d) (index j.s d (j.s.Q-1)) u))
    (route : pathFrom j.s (port j o i u) d true m) :
    carries j.s f d m ((port j o i u).side d).old := by
  subst i
  have small := within d (by have := (stages j.s).1;omega : 0 < j.s.Q)
  have ok := within d (by have := (stages j.s).1;omega : j.s.Q-1 < j.s.Q)
  have last := call.action.before.le.trans call.endAt
  have peer := observe a j b ⟨first,last⟩ neighbor small ok (across j o d)
  have eq := (fromBody route (address a j b small call) peer.1).2
  subst m
  exact fromBank peer outgoing

theorem crossing {early late : Time} {start : ℕ}
    (send : Stretch j (body j o d) early late start)
    (earliest : early ≤ lo) (latest : v ≤ late)
    (outgoing : resident j (body j o d) (index j.s d (j.s.Q-1)) early v d false f) :
    behind j o lo hi v d true f (index j.s d 0) := by
  intro w u t call cut first m h
  have when := call.action.before.le.trans cut
  have time := earliest.trans first
  exact boundary a j b rfl call first (send.strip.rows u ⟨time,when.trans latest⟩)
    (outgoing ⟨time,when⟩) h

theorem upperRow
    (members : ∀ ⦃u⦄, u ∈ Set.Icc lo v → Nineteen.members j.r j.h (body j o d) u)
    (send : resident j (body j o d) (index j.s d (j.s.Q-1)) lo v d false f)
    (recv : ∀ ⦃i⦄, i < j.s.Q → resident j o i lo v d true f)
    (on : i < j.s.Q)
    (call : Read j o lo hi i w u t) (time : u ∈ Set.Icc lo v) :
    coming j.s f d true (port j o i u) := by
  intro m h
  obtain ⟨n,ok,eq⟩ : ∃ n, n < j.s.Q ∧ i = index j.s d n :=
    ⟨_,within d on,(reflect d on).symm⟩
  subst i
  cases n with
  | zero => exact boundary a j b rfl call time.1 (members time) (send time) h
  | succ n =>
    have small := within d (Nat.lt_of_succ_lt ok)
    have last := call.action.before.le.trans call.endAt
    have peer := observe a j b ⟨time.1,last⟩ (b.strip.rows u ⟨time.1,last⟩) on small (ahead j o d ok)
    have ord := sameBand h ok (address a j b on call) peer.1
    subst m
    exact fromBank peer (recv small time)

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

