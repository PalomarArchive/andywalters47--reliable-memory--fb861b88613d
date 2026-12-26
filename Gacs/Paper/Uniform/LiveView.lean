module

public import Gacs.Paper.Uniform.LiveProtect
public import Gacs.Paper.Uniform.LiveFence
public import Gacs.Paper.Uniform.LiveMask
public import Gacs.Paper.Uniform.LivePorts
public import Gacs.Paper.Control.Output

/-! I → F and L. One executable local update at the interfaces
of Cpt.Output and the pending wide coding stages. It computes the
per-address vote, scalar mail and bulk command from the same old
masked triple as the active Control step. Missing wide coding and
the literal template realization are separate obligations. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve
open scoped Control

structure Memory where
  fresh : Bool := false
  latch : Latch := {}
  rack : Rack := fun _ _ _ => none
  courier : Bool → Letter := fun _ => none
  votes : Votes := {}
  retained : Bool := false
  drawn : Bool := false
  narrow : Thread := fun _ => false

structure View where
  head : Face
  old : Memory
  bit : Bool
  rand : Bool
  result : Control.Decision
  color : Bool
  marchCount : ℕ

structure Config where
  mode : Reading
  setup : ℕ
  upperUtility : ℕ

structure Effect where
  vote : Control.Decision
  mail : Memory
  orders : Orders
  pending : Option Need

def View.card (x : View) : Card := ⟨x.head,x.old.rack⟩
def View.out (x : View) : Terminal := ⟨x.old.votes,x.bit,x.head.addr,x.head.age⟩
def View.localMail (x : View) (k : Bool) : Courier := ⟨x.head,x.old.courier k⟩

def ports {X Y : Type} (i : Ten.Input X) (f : X → Y) : Ten.Input Y :=
  ⟨f i.center,fun j => f (i.side j),i.adjacent⟩

def finish (o : Orders) :=
  let p := o.pair Slot.util none Slot.hold
  let a := p.pair (Slot.display false) none (Slot.temp false)
  a.pair (Slot.display true) none (Slot.temp true)

/-- The two physical courier stamps represent Cur and Prev
of the sole scheduled direction. The other direction has
no concurrent leg. The first step clears the active stamp. -/
def wavePorts (i : Ten.Input View) (k : Bool) : Ten.Input Courier :=
  ⟨i.center.localMail k,fun j =>
    let a := i.side j
    a.localMail (if a.head.age == i.center.head.age then k else !k),i.adjacent⟩

/-- Marching soldiers (§8.10) on the local copy slice only.
Between age advances both snapshots persist, including just
after an age advance into the next task. -/
def carrying (s : Level) (i : Ten.Input View) (leg : Option Leg) (o : Orders)
    (advance : Bool := true) : (Bool → Letter) × Orders :=
  match leg with
  | none => (i.center.old.courier,o)
  | some z =>
    if advance then
      let k := z.route.travel
      let a := z.step s (wavePorts i k) o
      ((fun j => if j == k then a.1 else i.center.old.courier k),z.route.remember a.2)
    else (i.center.old.courier,o)

theorem carrying_none (s : Level) (i : Ten.Input View) (o : Orders) (a : Bool) :
    (carrying s i none o a).2 = o := rfl

/-- A single old Rand, chosen at address zero one age before
the random encoding starts. Wait for two more switches of the reloaded
March counter to give the selection a dated, visible anchor. Repeated calls at this age cannot
redraw. An observed Finish resets the pulse. -/
def sample (v : Visit) (x : View) : Bool × Bool :=
  let c := clock v.s x.head.age
  if !x.head.member || x.head.addr != 0 then (false,false)
  else if c.computing && c.round == 2 && decide (c.tick < c.unit) then (false,false)
  else if c.tail && c.tick == 3*c.unit+1+v.code && (!x.old.drawn && decide (x.marchCount ≤ 130)) then (true,x.rand)
  else (x.old.drawn,x.old.retained)

def lines (x : View) := feed x.old.narrow
  ⟨x.bit,x.old.retained && x.head.addr == 0,x.color,fun j => (x.old.latch.port j).adj⟩

def weave (i : Ten.Input View) (o : Orders) : Thread := fun m =>
  let r (x : Ref) := lines (atSide i x.1) x.2
  if !Ribbon.stored m then false
  else if o.put.any (fun z => z.2 == m) then false
  else match o.move m with
  | none => actBit r (i.center.old.narrow m) (o.action m)
  | some (d,p) => r (some d,p)

/-- Narrow bits mirror only complement transport, legalization,
the Hold vote, random overlay and Finish. Copy, packet slices,
displays, symbolic drawers and orders on old bulk operands
never acquire an implicit narrow action. -/
def sharedSlot (m : ℕ) :=
  let a := m / 2
  a == Slot.util || a == Slot.retrieved false || a == Slot.retrieved true ||
    a == Slot.hold || a == markedSlot ||
    a == Slot.link false false false || a == Slot.link false true false ||
    a == Slot.link true false false || a == Slot.link true true false

def mirror (base : Orders) : Orders :=
  {move := fun j => if sharedSlot j then base.move j else none
   action := fun j => if sharedSlot j then base.action j else .keep}

/-- A payload codec can write only on its own ribbon. -/
def scalarJob (n : Need) (o : Orders) : Orders :=
  match n.scope with
  | .payload _ => {}
  | _ => o

def narrowRow (base : Orders) (jobs : Rows) (n : Option Need) :=
  merge (mirror base) ((n.map (fun u => scalarJob u jobs.narrow)).getD {})

end Gacs.Paper.Uniform.Live
