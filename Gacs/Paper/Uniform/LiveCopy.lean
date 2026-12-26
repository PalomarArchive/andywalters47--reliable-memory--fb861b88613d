module

public import Gacs.Paper.Uniform.LiveLeg

/-! I → F. A scheduled physical copy. Each leg starts by
clearing the mailbox. Ten Q ages cover the one clear and
the nine Q bound of Fabric.Path.bill, conditional on the
handoffs. The data and the two parity bands have independent
transfers. No parity is inferred from a raw data byte. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve

structure Courier where
  who : Face
  mail : Letter

structure Leg where
  route : Copy
  tick : ℕ
  deriving BEq, Repr, Inhabited

def readNeighbor (s : Level) (i : Ten.Input Courier) (j : Bool) :=
  if edge s i.center.who (i.side j).who j (i.adjacent j) == .same then
    (i.side j).mail
  else none

/-- §8.10: the communicated inner slice has a second box.
Read that old slice when the peer has already advanced. -/
def Copy.remember (c : Copy) (o : Orders) :=
  o.act (c.inner+1) (.copy (none,c.inner))

def Copy.dispatch (c : Copy) (m : Mutation) (previous : Bool) (o : Orders) :=
  match m with
  | .move a _ => c.write (.move a (c.inner + previous.toNat)) o
  | _ => c.write m o

def Leg.step (s : Level) (l : Leg) (i : Ten.Input Courier) (o : Orders) : Letter × Orders :=
  let c := l.route
  let a := i.center.who.addr
  let x := a.toNat
  let old := i.center.mail
  if !(i.center.who.member || i.center.who.germ) || decide (a < 0 ∨ s.Q ≤ a) then (none,o)
  else if l.tick == 0 then (none,o.act c.inner (.fill false))
  else if c.src.start == c.dst.start then (none,c.aligned x o)
  else
    let d := readNeighbor s i c.travel
    let u := readNeighbor s i (!c.travel)
    let m := (c.post x old d).getD (c.move x old u d)
    let past := (i.side (!c.travel)).who.age != i.center.who.age
    (m.replace old,c.receive x old (c.dispatch m past o))

/-- Reserve a second leg even when the first is direct. -/
def Copy.run (s : Level) (c : Copy) (age : ℕ) : Option Leg :=
  if 20*s.Q ≤ age then none else
    (c.route s.Q (decide (10*s.Q ≤ age))).map (fun m => ⟨m,age%(10*s.Q)⟩)

def columns (s : Level) := s.Q / s.next.P
def span (s : Level) := s.P * columns s

def low (bank : ℕ) := Slot.box bank false
def high (bank : ℕ) := Slot.box bank true

def lane (box start : ℕ) : Location := ⟨start,.bank box⟩

/-- At the spread end the data occupy the whole low band.
On the high band the two consecutive intervals of length
columns hold respectively the low and high Pl-redun boxes.
2*columns ≤ span, since P ≥ 2. The physical half placement
is preserved by copying in the original order. -/
def unload (s : Level) (i dst start part : ℕ) : Copy :=
  let n := columns s
  if part == 0 then ⟨⟨i*n,.stack s.P⟩,lane (low dst) start,span s⟩
  else
    let y := if part == 1 then 0 else n
    ⟨lane (Slot.box Slot.redun (part != 1)) (i*n),lane (high dst) (start+y),n⟩

def Copy.reverse (c : Copy) : Copy := ⟨c.dst,c.src,c.length⟩

/-- One upper track packet. The parity periods can be
disabled only when lifting data not yet encoded. -/
def spread (s : Level) (i dst start age : ℕ) (back : Bool) (plain : Bool := false) :
    Option Leg :=
  let part := age/(20*s.Q)
  if s.next.P ≤ i ∨ 3 ≤ part ∨ (plain ∧ 0 < part) then none
  else
    let u := unload s i dst start part
    let c := if back then u.reverse else u
    c.run s (age%(20*s.Q))

def transferOne (s : Level) (a b x y n age : ℕ) :=
  (Copy.mk (lane a x) (lane b y) n).run s age

def transferPair (s : Level) (a b x y n age : ℕ) : Option Leg :=
  let h := decide (20*s.Q ≤ age)
  transferOne s (Slot.box a h) (Slot.box b h) x y n (age%(20*s.Q))

theorem high_room (s : Level) : 2 * columns s ≤ span s := by
  have w := s.plan.wide.trans (Eleven.divides_colony s.plan s.n).1
  exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ 9).trans w)

end Gacs.Paper.Uniform.Live
