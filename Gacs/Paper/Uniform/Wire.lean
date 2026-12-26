module

public import Gacs.Paper.S20.Control

/-! I → F, §19.3 pp.187–188. The control is the explicit serialization of
the upper D. The auxiliary word holds utility then the full packet array.
The scalar bus sees the serialized controller, narrow utility,
Rand and both adjacency bits. The §19.8 descriptors refer to
complete wide fields by index. Identity Pl-trans in 3.1 makes
the two edge slices unnecessary as scalar arguments. -/

@[expose] public section

namespace Gacs.Paper.Uniform

open Strong (Word)

noncomputable section

/-- s is the simulating level. All three widths below refer to the
simulated cell. The utility width excludes its serialized D fields. -/
structure Bus (s : Twelve.Level) where
  control : ℕ
  utility : ℕ
  packet : ℕ

namespace Bus
variable {s : Twelve.Level} (b : Bus s)

def aux := b.utility + (s.next.P + Twenty.mailCount s) * b.packet
def portBits (_b : Bus s) := 3

def payloadBits (s : Twelve.Level) := Nat.clog 2 s.next.P
def mailboxBits (s : Twelve.Level) := Nat.clog 2 (Twenty.mailCount s)
def copyBits (s : Twelve.Level) := 1 + payloadBits s + mailboxBits s
def moveBits (s : Twelve.Level) := 2 + mailboxBits s

def gateBits (s : Twelve.Level) := 3 + 3*moveBits s

/-- Charge both packet descriptors and, per auxiliary field,
a peer move and a gate with three independent old operands. -/
def orderBits (_b : Bus s) :=
  2 + 2*copyBits s + Twenty.mailCount s * (moveBits s + gateBits s)
def tail := b.portBits + b.orderBits
def count := b.control + b.utility + b.tail

def utilityOfAux (a : Word b.aux) : Word b.utility :=
  fun i => a (Fin.castAdd _ i)

def packets (a : Word b.aux) : Twenty.Packets s b.packet :=
  fun j t => a (Fin.natAdd b.utility (finProdFinEquiv (j,t)))

def join (u : Word b.utility) (v : Twenty.Packets s b.packet) : Word b.aux :=
  Fin.append u (fun i => v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

def controlOf (x : Word b.count) : Word b.control :=
  fun i => x (Fin.castAdd b.tail (Fin.castAdd b.utility i))

def utilityOf (x : Word b.count) : Word b.utility :=
  fun i => x (Fin.castAdd b.tail (Fin.natAdd b.control i))

def fields (d : Word b.control) (u : Word b.utility) (v : Word b.tail) : Word b.count :=
  Fin.append (Fin.append d u) v

def header (d : Word b.control) (u : Word b.utility) :=
  b.fields d u (fun _ => false)

def project (d : Word b.control) (a : Word b.aux) :
    Word b.count × Twenty.Packets s b.packet :=
  (b.header d (b.utilityOfAux a), b.packets a)

/-- Actual control fields survive projection without reference to any packet. -/
theorem controlOf_proj (d : Word b.control) (a : Word b.aux) :
    b.controlOf (b.project d a).1 = d := by
  funext i
  simp only [project,header,fields,controlOf,Fin.append_left]

/-- The utility fields precede the packet array. -/
theorem utilityOf_proj (d : Word b.control) (a : Word b.aux) :
    b.utilityOf (b.project d a).1 = b.utilityOfAux a := by
  funext i
  simp only [project,header,fields,utilityOf,Fin.append_left,Fin.append_right]

/-- Packet ordering is row-major with one row per upper payload packet. -/
theorem join_proj (d : Word b.control) (a : Word b.aux) :
    b.join (b.utilityOf (b.project d a).1) (b.project d a).2 = a := by
  rw [utilityOf_proj]
  funext i
  change Fin (b.utility + (s.next.P + Twenty.mailCount s) * b.packet) at i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [join,Fin.append_left,utilityOfAux]
  · simp only [join,Fin.append_right,project,packets,Prod.mk.eta,Equiv.apply_symm_apply]

/-- The physical header and payload determine the whole deterministic
letter even for a malformed vacancy. -/
theorem project_inj {d e : Word b.control} {a c : Word b.aux}
    (h : b.project d a = b.project e c) : d=e ∧ a=c := by
  constructor
  · rw [← b.controlOf_proj d a, h, b.controlOf_proj]
  · have eq := congrArg (fun v : Word b.count × Twenty.Packets s b.packet =>
      b.join (b.utilityOf v.1) v.2) h
    exact (b.join_proj d a).symm.trans (eq.trans (b.join_proj e c))

/-- No argument of payload size is on the standard work tape.
Both neighboring decoded mail banks enter via Twenty.bulk. -/
def ports (rand : Bool) (adj : Bool → Bool) : Word b.portBits :=
  ![rand,adj false,adj true]

/-- The same loader serves either side, as required by Twenty.argument.
Unused command positions are initialized to zero. -/
def load (d : Word b.control) (a : Word b.aux) (rand : Bool) (adj : Bool → Bool) :
    Word b.count :=
  b.fields d (b.utilityOfAux a) (Fin.append (b.ports rand adj) (fun _ => false))

def order (x : Word b.count) : Word b.orderBits :=
  fun i => x (Fin.natAdd (b.control+b.utility) (Fin.natAdd b.portBits i))

/-- Low tag bit, high tag bit, packet index and first utility offset.
Both indices use little-endian binary. -/
def tag (x : Word b.count) (high : Bool) :=
  b.order x ⟨if high then 1 else 0, by unfold orderBits; split <;> omega⟩

def bitAt (x : Word b.count) (i : ℕ) :=
  if h : i < b.orderBits then b.order x ⟨i,h⟩ else false

def read (x : Word b.count) (i k : ℕ) :=
  Nine.asNat (Nine.bits (b.order x) i (i+k))

def pair (x : Word b.count) (j : Bool) : Option (Twenty.Piece s × Twenty.Box s) :=
  let a := if j then 2 + copyBits s else 2
  if b.bitAt x a then
    let i := b.read x (a+1) (payloadBits s)
    let m := b.read x (a+1+payloadBits s) (mailboxBits s)
    if g : i < s.next.P then
      if f : m < Twenty.mailCount s then some (⟨i,g⟩,⟨m,f⟩) else none
    else none
  else none

def peer (x : Word b.count) (j : Twenty.Box s) : Option (Bool × Twenty.Box s) :=
  let a := 2 + 2*copyBits s + j.val * moveBits s
  if b.bitAt x a then
    let m := b.read x (a+2) (mailboxBits s)
    if f : m < Twenty.mailCount s then some (b.bitAt x (a+1),⟨m,f⟩) else none
  else none

def sourceOf (s : Twelve.Level) (n : ℕ) : Option (Twenty.LaneSource s) :=
  let box := n/4
  if h : box < Twenty.mailCount s then
    match n%4 with
    | 0 => some (none,⟨box,h⟩)
    | 1 => some (some false,⟨box,h⟩)
    | 2 => some (some true,⟨box,h⟩)
    | _ => none
  else none

/-- Unused operands do not invalidate a command. An invalid active
operand or a reserved tag leaves the destination unchanged. -/
def opOf (s : Twelve.Level) (n : ℕ) : Twenty.LaneOp s :=
  let m := 2^moveBits s
  let a := sourceOf s (n/8%m)
  let c := sourceOf s (n/8/m%m)
  let d := sourceOf s (n/8/m/m%m)
  match n%8, a, c, d with
  | 1, _, _, _ => .fill false
  | 2, _, _, _ => .fill true
  | 3, some i, _, _ => .copy i
  | 4, some i, some j, _ => .xor i j
  | 5, some i, some j, _ => .and i j
  | 6, some i, some j, some k => .vote i j k
  | _, _, _, _ => .identity

def gate (x : Word b.count) (j : Twenty.Box s) : Twenty.LaneOp s :=
  let a := 2 + 2*copyBits s + Twenty.mailCount s*moveBits s + j.val*gateBits s
  opOf s (b.read x a (gateBits s))

def idle (x : Word b.count) (wipe : Bool) : Twenty.Command s b.count b.packet :=
  ⟨wipe,b.header (b.controlOf x) (b.utilityOf x),none,none,(fun _ => none),fun _ => .identity⟩

/-- When the high tag is clear, the low one requests erasure.
Otherwise the two local copies and the separate peer moves
are enabled by their own flags. Outside indices disable only
the corresponding descriptor. -/
def command (x : Word b.count) : Twenty.Command s b.count b.packet :=
  if b.tag x true then
    ⟨false,b.header (b.controlOf x) (b.utilityOf x),b.pair x false,b.pair x true,b.peer x,b.gate x⟩
  else b.idle x (b.tag x false)

end Bus
end
end Gacs.Paper.Uniform
