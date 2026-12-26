module

public import Gacs.Paper.Uniform.LiveRefresh

/-! I → F. Inside a protected 19.11 pass: read the actual
broadcast scalar order. Bring three *decoded old* operands
to the same column interval. One lower gate computes the
pointwise result there. Return that window to its contiguous
drawer in the new complement. Old inputs stay immutable. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Twenty

def symbol (s : Level) (aux n : ℕ) :=
  let b := simulated s aux
  let w := b.fields (fun _ => false) (fun _ => false)
    (Fin.append (fun _ : Fin b.portBits => false) (fun i => n.testBit i.val))
  b.command w

def home (side : Option Bool) :=
  match side with
  | none => Slot.arg 1
  | some false => Slot.arg 0
  | some true => Slot.arg 2

abbrev Operand := ℕ × ℕ
def operand {s : Level} (a : LaneSource s) : Operand := (home a.1,a.2.val*span s)

def loadSlot (i : ℕ) := low (Slot.toUpdate i)
def answer := low Slot.updated
def resultSlot := Slot.plUpdate 0
def postSlot := Slot.plUpdate 1
def readSlot := Slot.plUpdate 2

structure Circuit where
  args : ℕ → Option Operand
  gate : Act

def single (op : Operand) : Circuit :=
  ⟨fun i => if i == 0 then some op else none,.copy (none,loadSlot 0)⟩

def double (a b : Operand) (e : Bool) : Circuit :=
  let x : Ref := (none,loadSlot 0)
  let y : Ref := (none,loadSlot 1)
  ⟨fun i => if i == 0 then some a else if i == 1 then some b else none,
    if e then .xor x y else .and x y⟩

def fromGate {s : Level} (j : Box s) : LaneOp s → Circuit
  | .identity => single (operand (none,j))
  | .fill b => ⟨fun _ => none,.fill b⟩
  | .copy a => single (operand a)
  | .xor a b => double (operand a) (operand b) true
  | .and a b => double (operand a) (operand b) false
  | .vote a b c => ⟨fun k => some (operand (if k == 0 then a else if k == 1 then b else c)),
      .vote (none,loadSlot 0) (none,loadSlot 1) (none,loadSlot 2)⟩

/-- Same destination priority as Twenty.Command.sent. A post
refers to the already unloaded and decoded old payload. -/
def circuit {s : Level} {n w : ℕ} (c : Command s n w) (j : Box s) : Circuit :=
  if (c.offer j).isSome then single (postSlot,0)
  else match c.peer j with
    | some (d,m) => single (operand (some d,m))
    | none => fromGate j (c.localOp j)

def inputForPacket {s : Level} {n w : ℕ} (c : Command s n w) (j : Box s) : Operand :=
  if (c.offer j).isSome then (postSlot,0) else operand (none,j)

namespace Visit
variable (v : Visit) {n w : ℕ} (c : Command v.s n w)

def perDrawer := 81*v.s.Q
def drawers := mailCount v.s * v.perDrawer

def doOne (j : Box v.s) (age : ℕ) : Task :=
  let k := circuit c j
  if age < 60*v.s.Q then
    let l := age / (20*v.s.Q)
    match k.args l with
    | none => blank
    | some (src,x) =>
      copy (transferOne v.s (low src) (loadSlot l) x 0 (span v.s) (age%(20*v.s.Q)))
  else if age < 61*v.s.Q then
    if v.point 0 (span v.s) then assign (fun o => o.act answer k.gate)
    else blank
  else
    copy (transferOne v.s answer (low resultSlot) 0 (j.val*span v.s) (span v.s)
      (age-61*v.s.Q))

def fillBank (age : ℕ) : Task :=
  let j := age/v.perDrawer
  if h : j < mailCount v.s then v.doOne c ⟨j,h⟩ (age%v.perDrawer) else blank

def stage (age : ℕ) : Task :=
  match c.toMail with
  | none => blank
  | some (i,_) =>
    if age < 60*v.s.Q then copy (spread v.s i.val Slot.refresh 0 age false)
    else v.payload true (whole Slot.refresh) (whole postSlot) (age-60*v.s.Q)

def readBack (r age : ℕ) : Task :=
  match c.fromMail with
  | none => blank
  | some (_,j) =>
    let x := inputForPacket c j
    if age < 20*v.s.Q then
      copy (transferOne v.s (low x.1) (low readSlot) x.2 0 (span v.s) age)
    else v.payload false (whole readSlot) (whole (Slot.check r)) (age-20*v.s.Q)

end Visit
end Gacs.Paper.Uniform.Live
