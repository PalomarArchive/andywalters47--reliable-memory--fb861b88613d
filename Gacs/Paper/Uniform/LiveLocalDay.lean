module

public import Gacs.Paper.Uniform.LiveLocalShadow

/-! §18.5. Only actual in-colony operands qualify at
zero and Q−1. The relative position used to read the
scalar stamp is the same one used for the data command. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


structure Day (v : Literal p m) (y : Wave.Triple s) (n : ℕ) (l : Leg) : Prop where
  now : active s.next n
  after : active s.next (n+1)
  task : ∀ i, inside s.next i → issuedAt v y i n = Live.copy (some l)

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    {l : Leg} (r : Day v y n l)

theorem insideSeat (s : Level) (x : ℤ) : inside s (Turn.seat s x) := by
  have g : (0:ℤ) < s.Q := by have := (stages s).1;omega
  exact ⟨Int.emod_nonneg _ g.ne',Int.emod_lt_of_pos _ g⟩

private theorem sameEdge {s : Level} {f g : Face} {k a : Bool}
    (ff : f.live = true) (gg : g.live = true) :
    (edge s f g k a == Edge.same) = decide (g.addr = f.addr + dir k) := by
  unfold edge
  simp only [ff,gg,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> simp_all only [decide_eq_true] <;> rfl

include h a

theorem interior (root : Turn.seat s.next x = 0) (q : active s.next n)
    (k b : Bool) :
    let u := edgesAt v d x i (atEnd s.next i n) b
    (edge s.next u.center.who (u.side k).who k (u.adjacent k) == Edge.same) =
      decide (inside s.next (i+sign k)) := by
  let t := atEnd s.next i n
  let u := d.oldInput v x t i
  have time := (last s.next i n).1.time a (by have := (lengths _ q).2;omega)
  have c := (h.sound t (by omega) ((last s.next i n).1.late q)).clock
  have z := face_now (root := root) h a q (last s.next i n).1
  have g : (u.side k).head.live = true := by
    unfold u
    rw [peerHead c]
    change decide ((d.site v x t (i+sign k)).data.center.2.1.kind.live) = true
    rw [Seed.member c]; decide
  have y : (u.side k).head.addr = Turn.seat s.next (x+(i+sign k)) := by
    unfold u; rw [peerHead c]; exact (c _).site
  change (edge s.next u.center.head (u.side k).head k (u.adjacent k) == .same) = _
  have here : u.center.head.addr = i := z.2.1
  have live : u.center.head.live = true := z.2.2.1
  rw [sameEdge live g,y,here]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change Turn.seat s.next _ = i+sign k ↔ _
  exact ⟨fun eq => eq ▸ insideSeat _ _,fun r => Seed.position root r⟩

include reads r

theorem side (k : Bool) (j : inside s.next (i+sign k)) :
    let t := atEnd s.next i n
    ((edgesAt v d x i t l.route.travel).side k).mail =
      signal v d x (i+sign k) (date s.next (i+sign k) n) l.route.travel := by
  let t := atEnd s.next i n
  let b := l.route.travel
  let g := d.oldInput v x t i
  have bound := (last s.next i n).1.time a (by have := (lengths _ r.now).2;omega)
  have c := (h.absolute t (by omega)).clock
  have memory : (g.side k).old = d.memo v x t (i+sign k) := Seed.neighbor c x i k
  have today : g.center.head.age = n := age h root a r.now (last s.next i n).1
  change (g.side k).old.courier (if (g.side k).head.age == g.center.head.age then b else !b) = _
  rw [memory,today]
  rcases adjacentAge (root := root) h a r.now k j r.after with e|e
  · have q : (g.side k).head.age = n := e.2
    rw [q,beq_self_eq_true,ite_eq_left rfl]
    exact unchanged h reads j r.now e.1 _
  have q : (g.side k).head.age = n+1 := e.2
  rw [q,ite_eq_right (by simp)]
  exact (unchanged h reads j r.after e.1 _).trans (shifted h reads j r.now l
    (by rw [r.task _ j];rfl))

theorem delivered (k : Bool) :
    readNeighbor s.next (edgesAt v d x i (atEnd s.next i n) l.route.travel) k =
      if inside s.next (i+sign k)
        then signal v d x (i+sign k) (date s.next (i+sign k) n) l.route.travel else none := by
  rw [readNeighbor,interior h a root r.now]
  simp only [decide_eq_true_eq]
  split
  next j => exact side h reads a r k j
  rfl

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
