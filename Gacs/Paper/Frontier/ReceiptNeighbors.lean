module

public import Gacs.Paper.Frontier.ReceiptTwin

/-! §18.1. At an internal hop the incoming lane is unchanged. At the other colony it flips. This also handles the reversed probe used by acknowledgment. A separate end condition excludes an outside arm masquerading as the next address. -/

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

def shutEnd (j : Stage D δ) (o : ℤ) (d : Bool) (u : Time) :=
  ∀ ⦃l⦄, ¬pathFrom j.s (port j o (index j.s d 0) u) d false l

variable {d : Bool}

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {d l m : Bool}
include b
theorem ordinaryEnd (time : u ∈ Set.Icc lo hi)
    (back : members j.r j.h (body j o d) u)
    (anchor : (port j o (index j.s d 0) u).center.head.addr = index j.s d 0) :
    shutEnd j o d u := by
  intro l h
  have small := within d (by have := (stages j.s).1;omega : 0 < j.s.Q)
  have ok := within d (by have := (stages j.s).1;omega : j.s.Q-1 < j.s.Q)
  have peer := observe a j b time back small ok (across j o d)
  exact Bool.false_ne_true (fromBody h anchor peer.1).1

theorem street (time : u ∈ Set.Icc lo hi)
    (on : i < j.s.Q) (anchor : (port j o i u).center.head.addr = i)
    (frame : l = false → i = index j.s d 0 → shutEnd j o d u)
    (far : l = true → members j.r j.h (body j o d) u)
    (path : pathFrom j.s (port j o i u) d l m) :
    (m = l ∧ ∃ k < j.s.Q, peerBank k ((port j o i u).side d) (memory j o k u)) ∨
    (l = true ∧ m = false ∧ ∃ k < j.s.Q, peerBank k ((port j o i u).side d)
      (memory j (body j o d) k u)) := by
  obtain ⟨n,ok,eq⟩ : ∃ n, n < j.s.Q ∧ i = index j.s d n :=
    ⟨_,within d on,(reflect d on).symm⟩
  subst i
  cases n with
  | zero =>
    have hit : l = true := by
      cases l
      · exact (frame rfl rfl path).elim
      rfl
    have last := within d (by have := (stages j.s).1;omega : j.s.Q-1 < j.s.Q)
    have peer := observe a j b time (far hit) on last (across j o d)
    exact .inr ⟨hit,(fromBody path anchor peer.1).2,_,last,peer⟩
  | succ n =>
    have small := within d (Nat.lt_of_succ_lt ok)
    have peer := observe a j b time (b.strip.rows u time) on small (ahead j o d ok)
    exact .inl ⟨sameBand path ok anchor peer.1,_,small,peer⟩

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

