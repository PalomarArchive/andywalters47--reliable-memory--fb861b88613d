module

public import Gacs.Paper.Uniform.LiveLocalHit
public import Gacs.Paper.Uniform.LiveLocalQuiet

/-! §§18.5,19.8. The two old physical operands used for
copying to and from true payload indices. Values are entire
packet words. No codec invocation or oracle is used here. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {w : ℕ} {o : Orders} {k : ℕ} {L : Place}

open Strong (Word)

def Allocated (s : Level) : Place → Prop
  | .stack n => n = s.next.P
  | .bank z => z < 60

structure Ports (s : Level) (c : Copy) : Prop where
  source : Allocated s c.src.place
  sink : Allocated s c.dst.place
  separate : c.src.place ≠ c.dst.place

def part (u : Packets s w) (L : Place) (j : ℕ) : Word w :=
  match L with
  | .stack _ => if e : j < s.next.P then u (payloadAt ⟨j,e⟩) else fun _ => false
  | .bank z => if e : z < mailCount s then u (mailAt ⟨z,e⟩) else fun _ => false

theorem part_box (u : Packets s w) (j : Box s) (k : ℕ) :
    part u (.bank j.val) k = u (mailAt j) := dite_eq_left j.isLt

theorem part_piece (u : Packets s w) (i : Piece s) :
    part u (.stack s.next.P) i.val = u (payloadAt i) := dite_eq_left i.isLt

theorem Ports.target {c : Copy} (g : Ports s c) : Target c := by
  have high : 60 ≤ c.inner := by unfold Copy.inner;cases c.travel <;> decide
  have y := g.sink
  constructor
  · intro e;rw [e] at y;exact (Nat.not_lt_of_le high y)
  intro e;rw [e] at y;exact (Nat.not_lt_of_le (high.trans (Nat.le_succ _)) y)

theorem actual {i : Piece s} {j : Box s} :
    Orders.pick s (some (i.val,j.val)) = some (i,j) := by
  have e : Orders.pick s (some (i.val,j.val)) =
      ((Orders.small i.val : Option (Piece s)) >>= fun a =>
        (Orders.small j.val : Option (Box s)) >>= fun b => some (a,b)) := rfl
  rw [e,Orders.small,dite_eq_left i.isLt]
  change (Orders.small j.val >>= fun b => some (i,b)) = _
  rw [Orders.small,dite_eq_left j.isLt];rfl

variable (B : Bus s) (z : Word B.count) (V : Ten.Input (Packets s B.packet))

theorem pushed (a : Piece s) (b : Box s) (e : o.put = some (a.val,b.val)) :
    (expected B z o).sent V b = V.center (payloadAt a) := by
  simp only [Command.sent,Command.offer,expected,e,actual,↓reduceIte]

theorem pulled (a : Piece s) (b : Box s) (e : o.get = some (a.val,b.val)) (nil : o.put = none)
    (j : Piece s) :
    (expected B z o).receive V j =
      if j = a then V.center (mailAt b) else V.center (payloadAt j) := by
  simp only [Command.receive,Command.posted,Command.offer,expected,e,nil,actual]
  rfl

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    (q : active s.next n) (u : during s.next i n t)
variable (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)

include h reads a q u md dry

theorem pushRow (j : Piece s) (b : Box s)
    (e : (outgoing v d x i t y n).put = some (j.val,b.val)) :
    d.array v (x+i) (t+1) (mailAt b) = d.array v (x+i) t (payloadAt j) := by
  have c := (h.absolute t (by have := u.time a (by have := lengths s.next q;omega);omega)).clock
  rw [Seed.next_mail c x i reads.cost b,(broad h reads a q u md dry).1]
  exact pushed _ _ _ _ _ e

theorem getRow (j : Piece s) :
    d.array v (x+i) (t+1) (payloadAt j) =
      (d.activeOrder v x t i (outgoing v d x i t y n)).receive (d.pack v x t i) j := by
  have c := (h.absolute t (by have := u.time a (by have := lengths s.next q;omega);omega)).clock
  rw [Seed.arrayNext c x i reads.cost,(broad h reads a q u md dry).1]
  exact Fin.append_left _ _ j

theorem pullRow (w : Piece s) (b : Box s)
    (e : (outgoing v d x i t y n).get = some (w.val,b.val))
    (nil : (outgoing v d x i t y n).put = none) (j : Piece s) :
    d.array v (x+i) (t+1) (payloadAt j) = if j = w then d.array v (x+i) t (mailAt b)
      else d.array v (x+i) t (payloadAt j) := by
  rw [getRow h reads a q u md dry]
  exact pulled _ _ _ _ _ e nil j

theorem keepRow (e : (outgoing v d x i t y n).get = none) (j : Piece s) :
    d.array v (x+i) (t+1) (payloadAt j) = d.array v (x+i) t (payloadAt j) := by
  rw [getRow h reads a q u md dry]
  simp only [Command.receive,Seed.activeOrder,expected,e]
  rfl

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
