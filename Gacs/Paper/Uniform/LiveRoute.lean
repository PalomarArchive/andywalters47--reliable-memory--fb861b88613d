module

public import Gacs.Paper.Uniform.LiveLatch
public import Gacs.Paper.Control.Record

/-! I → G → F. The old scalar mail fields, §18 Edge predicate
and directed crossing. Each (F,G) has its own address/receipt.
The two wide fields have no scalar data projection. Age is
repeated as a stamp to distinguish successive sweeps to the same
(Fromaddr, Toaddr). Neither clocks nor stamps prove freshness. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve

structure Face where
  addr : ℤ
  age : ℕ
  live : Bool
  member : Bool
  germ : Bool
  doomed : Bool
  new : Bool
  deriving BEq, Repr, Inhabited

def face {s : Level} (d : Control.D s) (fresh : Bool) : Face :=
  let c := d.core.val
  ⟨c.addr.val,c.age.val,decide c.kind.live,decide (c.kind = .member),
    decide (c.kind = .germ),c.doomed,fresh⟩

def dir (k : Bool) : ℤ := if k then 1 else -1

def endAddr (s : Level) (k : Bool) : ℤ := if k then s.Q-1 else 0

inductive Edge where
  | same
  | touching
  | extended
  | absent
  deriving BEq, Repr, Inhabited

/-- §10.6, §18 p.172. A visible one-sided contact may leave a gap.
Only physically adjacent zero distances mean a touching colony. -/
def edge (s : Level) (x y : Face) (j adjacent : Bool) : Edge :=
  let a := (x.addr - endAddr s j) * dir j
  let b := (y.addr - endAddr s (!j)) * dir (!j)
  if !x.live || !y.live then .absent
  else if y.addr = x.addr + dir j then .same
  else if adjacent ∧ a = 0 ∧ b = 0 then .touching
  else if 0 ≤ a ∧ 0 ≤ b ∧ (a = 0 ∨ b = 0) then .extended
  else .absent

inductive Field where
  | age | doomed | newborn | util | pay
  deriving BEq, Repr, Inhabited

structure Stamp where
  origin : ℕ
  target : ℕ
  posted : ℕ
  flag : Bool
  adj : Bool
  deriving BEq, Repr, Inhabited

abbrev Letter := Option Stamp
abbrev Rack := Bool → Bool → Field → Letter

structure Card where
  here : Face
  mail : Rack

def track (k land : Bool) (f : Field) := Slot.link k land (f == .pay)

def issued (x : Face) (f : Field) : Stamp :=
  let v := match f with
    | .doomed => x.doomed
    | .newborn => x.new
    | _ => false
  ⟨x.addr.toNat,x.addr.toNat,x.age,v,false⟩

def stamped (e : Edge) (a : Stamp) : Stamp :=
  match e with
  | .touching => {a with adj := true}
  | .extended => {a with adj := false}
  | _ => a

/-- In the positive orientation ordered origins and targets
increase by zero or one. In the negative orientation reflect
both inequalities, including across the boundary. -/
def near (j : Bool) (x y : ℕ) :=
  if j then decide (x ≤ y ∧ y ≤ x+1) else decide (y ≤ x ∧ x ≤ y+1)

def ordered (j : Bool) (a b : Letter) :=
  match a,b with
  | some x,some y => near j x.origin y.origin && near j x.target y.target
  | _,_ => true

/-- A receive lane can cross from a send lane. A send lane
cannot read backwards through the same external edge. -/
def path (e : Edge) (source land : Bool) : Option Bool :=
  match e with
  | .same => some land
  | .absent => none
  | _ => if source == land then some (!land) else none

/-- The stamp and source of the packet are selected in
one branch. Changing a peer changes its data source too. -/
structure Read where
  letter : Letter
  bank : ℕ
  deriving BEq, Repr, Inhabited

variable (s : Level) (i : Ten.Input Card) (k land : Bool) (f : Field)

def incoming (literal : Bool := false) : Read :=
  let j := !k
  let e := edge s i.center.here (i.side j).here j (i.adjacent j)
  let port := if literal then some land else path e true land
  match port with
  | none => ⟨none,0⟩
  | some l => ⟨((i.side j).mail k l f).map (stamped e),track k l f⟩

def forward : Letter :=
  let e := edge s i.center.here (i.side k).here k (i.adjacent k)
  (path e false land).bind (fun b => (i.side k).mail k b f)

/-- A receiving stamp may gain Adj as the message crosses.
Compare the old stamp after that deterministic edit. -/
def ack (a : Stamp) : Bool :=
  let e := edge s i.center.here (i.side k).here k (i.adjacent k)
  forward s i k land f == some (stamped e a)

end Gacs.Paper.Uniform.Live

