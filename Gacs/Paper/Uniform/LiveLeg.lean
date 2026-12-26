module

public import Gacs.Paper.Uniform.LivePost

/-! I → F, p.175–178. A local Copy of §18.5. One of the
locations has width one. The larger width is a multiplicity of
the smaller one. Rightward copies post the high slice first,
leftward the low slice first. All offsets below are *physical*
column numbers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve

inductive Place where
  | stack (width : ℕ)
  | bank (box : ℕ)
  deriving BEq, Repr, Inhabited

def Place.w : Place → ℕ
  | .stack w => w
  | .bank _ => 1

structure Location where
  start : ℕ
  place : Place
  deriving BEq, Repr, Inhabited

structure Copy where
  src : Location
  dst : Location
  length : ℕ
  deriving BEq, Repr, Inhabited

namespace Copy
variable (c : Copy)

def travel := decide (c.src.start ≤ c.dst.start)
def out := c.length / c.src.place.w
def into := c.length / c.dst.place.w
def disjoint :=
  decide (c.src.start+c.out ≤ c.dst.start ∨ c.dst.start+c.into ≤ c.src.start)
def direct := c.disjoint || (c.src.place.w == 1 && c.dst.place.w == 1)

def start (x : ℕ) := decide (c.src.start ≤ x ∧ x < c.src.start + c.out)
def finish (x : ℕ) := decide (c.dst.start ≤ x ∧ x < c.dst.start + c.into)

def first (x : ℕ) := x == (if c.travel then c.src.start+c.out-1 else c.src.start)
def back (x : ℕ) := x == (if c.travel then c.src.start else c.src.start+c.out-1)
def next (x : ℕ) := if c.travel then x+1 else x-1
def top := if c.travel then c.src.place.w-1 else 0
def bottom := if c.travel then 0 else c.src.place.w-1

def target (x pos : ℕ) :=
  c.dst.start + ((x-c.src.start)*c.src.place.w + pos) / c.dst.place.w

def sourceIndex (m : Stamp) := (m.target-c.dst.start) % c.src.place.w
def targetIndex (m : Stamp) := (m.origin-c.src.start) % c.dst.place.w

def make (x pos : ℕ) : Stamp := ⟨x,c.target x pos,0,false,false⟩

def inner := Slot.box (Slot.inner c.travel) false

/-- For unequal widths with intersecting intervals, first
use the disjoint end window of p.177. It is disjoint from
the wide interval when 3*length ≤ Q. -/
def route (Q : ℕ) (second : Bool) : Option Copy :=
  if c.direct then if second then none else some c
  else
    let wide := if c.src.place.w == 1 then c.dst else c.src
    let spare := if c.length ≤ wide.start then 0 else Q-c.length
    let temp : Location := ⟨spare,.bank (Slot.box Slot.buffer false)⟩
    if second then some ⟨temp,c.dst,c.length⟩ else some ⟨c.src,temp,c.length⟩

def vacant (old : Letter) (x : ℕ) (ahead : Letter) :=
  old.isNone || old == ahead || old.any (fun a => a.target == x)

/-- The cleared interval of Algorithm 18.5 is required
before the first invocation. 'ahead' is the old downstream
neighbor. A local arrival authorizes replacement only at
that destination. -/
def post (x : ℕ) (old ahead : Letter) : Option Mutation :=
  if !c.start x then none else
  match old with
  | none =>
    if c.first x || ahead == some (c.make (c.next x) c.bottom) then
      some (.post (c.make x c.top))
    else none
  | some a =>
    if a.origin != x || old != ahead then none else
    let j := c.sourceIndex a
    if j != c.bottom then some (.post (c.make x (if c.travel then j-1 else j+1)))
    else if c.back x then some .clear else none

def move (x : ℕ) (old behind ahead : Letter) : Mutation :=
  let fits (a : Letter) := before .guarded ⟨x,0,true,true,false,false,false⟩
    c.travel true a c.travel
  if !(fits old && ordered c.travel old ahead) then .clear
  else if vacant old x ahead && fits behind && ordered (!c.travel) old behind then
    match behind with
    | none => .clear
    | some a => .move a c.inner
  else .keep

def write (m : Mutation) (o : Orders) : Orders :=
  match m with
  | .keep => o
  | .clear => o.act c.inner (.fill false)
  | .post a =>
    match c.src.place with
    | .stack _ => {o with put := some (c.sourceIndex a,c.inner)}
    | .bank z => o.take c.inner (none,z)
  | .move _ z => o.take c.inner (some (!c.travel),z)

/-- The paid receive latch reads the old mailbox at this
address. A simultaneous peer movement cannot give the local
packet an opposite side's post-switch value. -/
def receive (x : ℕ) (old : Letter) (o : Orders) : Orders :=
  match old with
  | none => o
  | some a =>
    if !c.finish x || a.target != x then o else
    match c.dst.place with
    | .stack _ => {o with get := some (c.targetIndex a,c.inner)}
    | .bank z => o.take z (none,c.inner)

/-- The stationary equal-width case needs no mail latency. -/
def aligned (x : ℕ) (o : Orders) : Orders :=
  if !c.finish x then o else
  match c.src.place,c.dst.place with
  | .bank z,.bank y => o.take y (none,z)
  | .stack _,.bank y => {o with put := some (0,y)}
  | .bank z,.stack _ => {o with get := some (0,z)}
  | _,_ => o

end Copy
end Gacs.Paper.Uniform.Live
