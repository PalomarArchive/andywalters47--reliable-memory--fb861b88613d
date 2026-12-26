module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalSibling

/-! §§8.10–11,18.5. Prev seen from the physical reader is
exactly the old broad packet, including at the leg boundary.
The next job, if any, need not be the same leg or direction. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable (room : Slot.boxes ≤ mailCount s)

def body (v : Literal p m) (d : Seed s) (x i : ℤ) (t : ℕ) (k b : Bool) :=
  d.array v (x+i) t (mailAt (laneBox room k b))

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y) (a : inside s.next i)
    (q : active s.next n) (u : during s.next i n t)
variable (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)

theorem Bare.combined {a b : Orders} (u : Bare a) (w : Bare b) : Bare (Live.merge a b) := by
  refine ⟨u.1,fun j k => ?_⟩
  have e := Prod.mk.inj (w.2 j k)
  have l : b.move (Slot.box (Slot.inner j) k) = none := e.1
  have r : b.action (Slot.box (Slot.inner j) k) = .keep := e.2
  simp only [Mail.code,Live.merge,l,r]
  exact u.2 j k

include h reads a q u md dry

theorem holdBody (small : t < atEnd s.next i n) (k b : Bool) :
    body room v d x i (t+1) k b = body room v d x i t k b := by
  have g : Bare (outgoing v d x i t y n) := by
    apply Bare.combined _ (broad h reads a q u md dry).2
    simp only [decide_eq_false small.ne]
    cases (issuedAt v y i n).leg <;> exact
      reserve v y i n _ (startClear s.next (d.port v x t i))
  exact oldBox h reads a q u md dry (laneBox room k b) (by simp [without,g.1]) (g.2 k b)

theorem unchangedBody (k b : Bool) :
    body room v d x i t k b = body room v d x i (date s.next i n) k b := by
  obtain ⟨lo,hi⟩ := u
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t lo ih =>
    have w : during s.next i n t := ⟨lo,by omega⟩
    rw [holdBody room h reads a q w md dry (by unfold atEnd;omega),ih (by omega)]

omit q u in
theorem shiftedBody {l : Leg} (r : Day v y n l) (sep : distinct l.route) :
    body room v d x i (date s.next i (n+1)) l.route.travel true =
      body room v d x i (date s.next i n) l.route.travel false := by
  obtain ⟨b,g⟩ := last s.next i n
  let t := atEnd s.next i n
  let c := l.route
  let a₀ := Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}
  let e := edgesAt v d x i t c.travel
  have out : outgoing v d x i t y n = c.remember (l.step s.next e a₀).2 := by
    unfold outgoing
    rw [r.task i a]
    simp only [t,decide_true]
    rfl
  have f := Spare.row room (Spare.step (l:=l) ((startClear s.next (d.port v x t i)).spare c) sep
    s.next e)
  rw [← g,← unchangedBody room h reads a r.now b md dry]
  exact rowRead h reads a r.now b md dry (laneBox room c.travel true)
    (laneBox room c.travel false) none (by rw [out];exact f.1) (by rw [out];exact f.2)

def past (z : Ten.Input Courier) (k : Bool) :=
  (z.side k).who.age != z.center.who.age

omit q u in
theorem sideBody {l : Leg} (r : Day v y n l) (sep : distinct l.route)
    (k : Bool) (j : inside s.next (i+sign k)) :
    let t := atEnd s.next i n
    let b := l.route.travel
    body room v d x (i+sign k) t b (past (edgesAt v d x i t b) k) =
      body room v d x (i+sign k) (date s.next (i+sign k) n) b false := by
  let t := atEnd s.next i n
  let b := l.route.travel
  let g := d.oldInput v x t i
  have today : g.center.head.age = n := age h root a r.now (last s.next i n).1
  change body room v d x (i+sign k) t b ((g.side k).head.age != g.center.head.age) = _
  rw [today]
  rcases adjacentAge (root:=root) h a r.now k j r.after with e|e
  · have z : (g.side k).head.age = n := e.2
    rw [z,show (n != n) = false by simp]
    exact unchangedBody room h reads j r.now e.1 md dry _ _
  have z : (g.side k).head.age = n+1 := e.2
  rw [z,show (n+1 != n) = true by simp]
  exact (unchangedBody room h reads j r.after e.1 md dry _ _).trans
    (shiftedBody room h reads j md dry r sep)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

