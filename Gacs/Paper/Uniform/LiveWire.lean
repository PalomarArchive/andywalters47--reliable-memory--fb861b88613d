module

public import Gacs.Paper.Wide.Order

/-! I → F, §§18–19. The executable local controller emits the real
symbolic order and never sees packet contents. In these files s is the
active cell's own level. A level encoded by its predecessor has s = t.next.
Each logical track has two boxes. Bits in one box cannot be shifted into
a different bit position in another box by the control order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Twenty

namespace Slot
def redun := 0
def util := 1
def retrieved (j : Bool) := 2 + j.toNat
def hold := 4
def vote (r : ℕ) := 5 + r
def arg (i : ℕ) := 8 + i
def display (j : Bool) := 11 + j.toNat
def temp (j : Bool) := 13 + j.toNat
def received (j : Bool) := 15 + j.toNat
def refresh := 17
def decoded := 18
def check (r : ℕ) := 19 + r
def toUpdate (i : ℕ) := 22 + i
def plUpdate (i : ℕ) := 25 + i
def updated := 28
/-- Before the first pass: three voted copies of one side flag, then the row that every pass reads.
These are narrow bits of boxes that Process alone uses otherwise. -/
def flagCheck (r : ℕ) := 22 + r
def flag (j : Bool) := 25 + j.toNat
def buffer := 29
def inner (k : Bool) := 30 + k.toNat
def link (k land pay : Bool) := 32 + 4*k.toNat + 2*land.toNat + pay.toNat
def work (i : ℕ) := 40 + i
def boxes := 128
def box (slot : ℕ) (high : Bool) := 2*slot + high.toNat
end Slot

/-- Physical bank addresses. None is center. -/
abbrev Ref := Option Bool × ℕ

inductive Act where
  | keep
  | fill (b : Bool)
  | copy (source : Ref)
  | xor (a b : Ref)
  | and (a b : Ref)
  | vote (a b c : Ref)
  deriving BEq, Repr, Inhabited

/-- A movement from a neighboring mailbox is an explicit §18
peer read. Local arithmetic and voting are separate instructions. -/
structure Orders where
  put : Option (ℕ × ℕ) := none
  get : Option (ℕ × ℕ) := none
  move : ℕ → Option (Bool × ℕ) := fun _ => none
  action : ℕ → Act := fun _ => .keep

namespace Orders

def act (o : Orders) (dst : ℕ) (op : Act) : Orders :=
  {o with action := fun j => if j = dst then op else o.action j}

def take (o : Orders) (dst : ℕ) (src : Ref) : Orders :=
  match src.1 with
  | none => o.act dst (.copy src)
  | some d => {o with move := fun j => if j = dst then some (d,src.2) else o.move j}

def pair (o : Orders) (dst : ℕ) (direction : Option Bool) (src : ℕ) : Orders :=
  let p := o.take (Slot.box dst false) (direction,Slot.box src false)
  p.take (Slot.box dst true) (direction,Slot.box src true)

def constant (o : Orders) (dst : ℕ) (b : Bool) : Orders :=
  (o.act (Slot.box dst false) (.fill b)).act (Slot.box dst true) (.fill b)

def majority (o : Orders) (dst a b c : ℕ) : Orders :=
  let one (p : Orders) (h : Bool) :=
    p.act (Slot.box dst h) (.vote (none,Slot.box a h) (none,Slot.box b h) (none,Slot.box c h))
  one (one o false) true

variable (t : Level)

def small {n : ℕ} (u : ℕ) : Option (Fin n) :=
  if e : u < n then some ⟨u,e⟩ else none

def pick (z : Option (ℕ × ℕ)) : Option (Piece t × Box t) := do
  let (i,m) ← z
  return (← small i, ← small m)

def shift (z : Option (Bool × ℕ)) : Option (Bool × Box t) := do
  let (d,m) ← z
  return (d,← small m)

def source (z : Ref) : Option (LaneSource t) := do return (z.1,← small z.2)

def gate : Act → Option (LaneOp t)
  | .keep => some .identity
  | .fill b => some (.fill b)
  | .copy z => do return .copy (← source t z)
  | .xor a b => do return .xor (← source t a) (← source t b)
  | .and a b => do return .and (← source t a) (← source t b)
  | .vote a b c => do return .vote (← source t a) (← source t b) (← source t c)

/-- For a raw state of level t.next use exactly the order format of
the processor underneath it. Invalid indices disable that instruction. -/
def emit (o : Orders) : ℕ :=
  Bus.encodeOrder (pick t o.put) (pick t o.get) (fun j => shift t (o.move j.val))
    (fun j => (gate t (o.action j.val)).getD .identity)

end Orders

def atSide {X : Type} (i : Ten.Input X) : Option Bool → X
  | none => i.center
  | some j => i.side j

end Gacs.Paper.Uniform.Live
