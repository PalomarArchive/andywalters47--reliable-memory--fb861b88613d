module

public import Gacs.Paper.Frontier.ReceiptRoute

/-! §18.1. Both comparisons used by a real edit reduce to the same old two-row invariant. The outward comparisons need no status from another system across an ordinary seam. -/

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

def flanks (j : Stage D δ) (o : ℤ) (d : Bool) (t : Time) :=
  separated j (body j o d) d t ∧ separated j o (!d) t

structure Connected (j : Stage D δ) (o : ℤ) (d : Bool) (t : Time) : Prop where
  left : members j.r j.h (body j o d) t
  right : members j.r j.h o t
  endGuard : flanks j o d t
  tags : tandem j o d t

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {d l : Bool}
theorem contacts (band : Stretch j (root j o d l) lo hi pivot)
    (time : u ∈ Set.Icc lo hi) (ok : i < j.s.Q)
    (self : (port j (root j o d l) i u).center.head.addr = i)
    (ready : Connected j o d u) :
    takes j.s (port j (root j o d l) i u) d l ∧
    checks j.s (port j (root j o d l) i u) d l := by
  constructor
  · refine doors a j band ok time self ?_ ?_ d id (ready.tags l) ?_
    · intro e; subst l; exact ready.endGuard.1
    · intro e; subst l; exact ready.left
    intro e; subst l; exact ready.tags false
  refine doors a j band ok time self ?_ ?_ d Bool.not ?_ ?_
  · cases l
    · intro e; contradiction
    intro _;exact ready.endGuard.2
  · cases l
    · intro _
      change members j.r j.h (body j (body j o d) (!d)) u
      rw [reflected];exact ready.right
    intro e;contradiction
  · rw [Bool.not_not]
    exact ready.tags l
  cases l
  · intro _ k inside
    change tied d true (memory j (body j (body j o d) (!d)) k u)
    rw [reflected]
    exact ready.tags true inside
  intro e;contradiction

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

