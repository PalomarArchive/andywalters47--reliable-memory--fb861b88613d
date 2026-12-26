module

public import Gacs.Paper.Uniform.LiveLocalStamp

/-! §§8.10,18.5. Each sender presents the old scalar stamp
for the selected age, using Cur or its retained Prev. No
assumption on the next leg's existence or direction. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    (q : active s.next n) (u : during s.next i n t)

def issuedAt (v : Literal p m) (y : Wave.Triple s) (i : ℤ) (n : ℕ) :=
  workJob v y i (n - s.next.process)

theorem peerHead (c : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t)
    (x i : ℤ) (k : Bool) :
    ((d.oldInput v x t i).side k).head = (d.oldInput v x t (i+sign k)).center.head := by
  let z := (d.site v x t i).blur
  have m : (Access.side k z).old = (current (d.site v x t (i+sign k))).old :=
    Seed.neighbor c x i k
  have b : ((Control.masked (ports (Access.input z) Cell.raw)).side k).2 =
      (d.site v x t (i+sign k)).data.center.2.1 := by
    rw [Access.old]
    change (z.seen.side k).2 = _
    rw [Access.seen,Sample.seen,Control.masked]
    have p : ((d.site v x t i).old.side k).2.kind = .member := (c _).here
    simp only [ite_eq_left (show ((d.site v x t i).old.side k).2.kind.live by rw [p];decide)]
    change (d.line v t (x+i+sign k)).2.1 = (d.line v t (x+(i+sign k))).2.1
    rw [add_assoc]
  change face ((Control.masked (ports (Access.input z) Cell.raw)).side k).2
    (Access.side k z).old.fresh = _
  rw [m,b];rfl

include h reads a q u

theorem issued :
    Access.job p (d.site v x t i).blur = issuedAt v y i n := by
  obtain ⟨g,b⟩ := u.bounds q
  rw [h.job reads a g b,u.real];rfl

theorem unchanged (k : Bool) :
    signal v d x i t k = signal v d x i (date s.next i n) k := by
  obtain ⟨lo,hi⟩ := u
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t lo ih =>
    have w : during s.next i n t := ⟨lo,by omega⟩
    rw [holdSignal h reads a q w (by unfold atEnd; omega),ih (by omega)]

omit u in
theorem shifted (l : Leg)
    (call : (issuedAt v y i n).leg = some l) :
    signal v d x i (date s.next i (n+1)) (!l.route.travel) =
      signal v d x i (date s.next i n) l.route.travel := by
  obtain ⟨b,g⟩ := last s.next i n
  have f : Access.selected p (d.site v x (atEnd s.next i n) i).blur = some l := by
    rw [Access.selected,issued h reads a q b,call]
  rw [← g,backup h reads a q b l f rfl,unchanged h reads a q b]

omit reads in
include root in
theorem face_now :
    let f := (d.oldInput v x t i).center.head
    f.age = n ∧ f.addr = i ∧ f.live = true ∧ f.member = true := by
  have q₁ := (lengths s.next q).2
  have c := (h.absolute t (by have := u.time a (by omega);omega)).clock
  refine ⟨age h root a q u,(Seed.located c root a).1,?_⟩
  change decide (d.site v x t i).data.center.2.1.kind.live = true ∧
    decide ((d.site v x t i).data.center.2.1.kind = .member) = true
  rw [Seed.member c]
  decide

omit reads u in
include root in
theorem adjacentAge (k : Bool) (there : inside s.next (i+sign k))
    (r : active s.next (n+1)) :
    let j := i+sign k
    let e := (d.oldInput v x (atEnd s.next i n) i).side k
    (during s.next j n (atEnd s.next i n) ∧ e.head.age = n) ∨
    (during s.next j (n+1) (atEnd s.next i n) ∧ e.head.age = n+1) := by
  let t := atEnd s.next i n
  have q₁ := (lengths s.next q).2
  have c := (h.sound t (by have := (last s.next i n).1.time a (by omega);omega) ((last s.next i n).1.late q)).clock
  have same := peerHead c x i k
  dsimp only
  rcases peerAge s.next n (j:=i+sign k) (i:=i) (by cases k <;> simp [sign]; omega) with g|g
  · exact Or.inl ⟨g,(congrArg Face.age same).trans (age h root there q g)⟩
  exact Or.inr ⟨g,(congrArg Face.age same).trans (age h root there r g)⟩

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
