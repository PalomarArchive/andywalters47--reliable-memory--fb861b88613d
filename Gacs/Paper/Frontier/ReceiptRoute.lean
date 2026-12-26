module

public import Gacs.Paper.Frontier.ReceiptNeighbors

/-! §18.1. The two directed rows and no other internal locations suffice for agreement of the age and utility routing controls. At the outer endpoints the channel may be blocked explicitly or by a second ordinary seam. -/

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

def root (j : Stage D δ) (o : ℤ) (d l : Bool) := if l then o else body j o d
def tandem (j : Stage D δ) (o : ℤ) (d : Bool) (t : Time) :=
  ∀ l, ∀ ⦃i⦄, i < j.s.Q → tied d l (memory j (root j o d l) i t)

def separated (j : Stage D δ) (x : ℤ) (d : Bool) (t : Time) :=
  shutEnd j x d t ∨ members j.r j.h (body j x d) t

theorem reflected (j : Stage D δ) (o : ℤ) (d : Bool) :
    body j (body j o d) (!d) = o := by
  cases d <;> simp [body,Ten.shift]

theorem mirror {k : ℕ} {m : Memory} {p : View} {d l : Bool}
    (same : peerBank k p m) (h : tied d l m) : tied d l p.old := by
  unfold tied
  rw [same.2.1]
  exact h

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {d l : Bool}
include b on

theorem doors (time : u ∈ Set.Icc lo hi)
    (anchor : (port j o i u).center.head.addr = i)
    (frame : l = false → separated j o d u)
    (far : l = true → members j.r j.h (body j o d) u)
    (c : Bool) (tag : Bool → Bool)
    (inner : ∀ ⦃k⦄, k < j.s.Q → tied c (tag l) (memory j o k u))
    (other : l = true → ∀ ⦃k⦄, k < j.s.Q → tied c (tag false) (memory j (body j o d) k u)) :
    ∀ ⦃m⦄, pathFrom j.s (port j o i u) d l m → tied c (tag m) ((port j o i u).side d).old := by
  have endAt (h : l = false) (eq : i = index j.s d 0) : shutEnd j o d u := by
    rcases frame h with hold|yes
    · exact hold
    subst i
    exact ordinaryEnd a j b time yes anchor
  intro m h
  rcases street a j b time on anchor endAt far h with ⟨rfl,k,inside,e⟩|⟨yes,rfl,k,inside,e⟩
  · exact mirror e (inner inside)
  exact mirror e (other yes inside)

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

