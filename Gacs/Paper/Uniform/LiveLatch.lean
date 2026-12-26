module

public import Gacs.Paper.Uniform.LiveWire

/-! I → F, 19.3–4. A latch at one actual address. All the
conditions and incoming offers read the old triple. Literal mode
shows exactly the first-safe-pair hazard. Guarded mode explicitly
debounces *presence*, without assuming that a real neighbor
necessarily supplies a fresh word on time. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve

inductive Reading where
  | literal
  | guarded
  deriving BEq, Repr

structure Offer where
  age : Option ℕ := none
  adj : Bool := false
  doomed : Option Bool := none
  newborn : Option Bool := none
  util : Option Ref := none
  pay : Option Ref := none
  deriving BEq, Repr, Inhabited

/-- Age of most recent distinct age delivery and the local age at
which it arrived. The latter is not an absolute time coordinate.
All fields reset on this cell's actual work-period crossing. -/
structure Heard where
  age : Option ℕ := none
  adj : Bool := false
  doomed : Bool := false
  newborn : Bool := false
  atAge : ℕ := 0
  deriving BEq, Repr, Inhabited

structure Latch where
  receiving : Bool := true
  port : Bool → Heard := fun _ => {}

variable (s : Level)

def margin := s.plan.K*s.Q
def quiet := margin s / 4

/-- Open at the lower end and closed at the upper. -/
def safe : Option ℕ → Bool
  | none => true
  | some x => decide (margin s < x ∧ x + margin s ≤ s.process)

def stale (age : ℕ) (p : Heard) := decide (p.atAge + quiet s ≤ age)
def mask (p : Heard) := p.doomed || (p.newborn && p.age.any (fun a => decide (a < margin s)))

def Heard.accept (age : ℕ) (p : Heard) (r : Offer) : Heard :=
  let fresh := r.age.isSome && r.age != p.age
  { age := if fresh then r.age else p.age
    atAge := if fresh then age else p.atAge
    adj := if r.age.isSome then r.adj else p.adj
    newborn := r.newborn.getD p.newborn
    doomed := r.doomed.getD p.doomed }

def candidate (mode : Reading) (age : ℕ) (p : Heard) : Heard :=
  if mode == .guarded && stale s age p then {} else p

def stop (mode : Reading) (age : ℕ) (old : Latch) :=
  (mode == .literal || decide (margin s ≤ age)) &&
    safe s (candidate s mode age (old.port false)).age &&
    safe s (candidate s mode age (old.port true)).age

/-- During a guarded freeze take the *same* previous snapshot
that passed the age test. A never-heard or expired side becomes
the encoded vacancy. Silence needs a separate §18 timing proof. -/
def hear (mode : Reading) (age : ℕ) (old : Latch) (arrive : Bool → Offer) : Latch :=
  if !old.receiving || decide (s.compute ≤ age) then old else
  let halt := stop s mode age old
  if mode == .guarded && halt then
    ⟨false, fun j => candidate s mode age (old.port j)⟩
  else
    ⟨!halt, fun j => (old.port j).accept age (arrive j)⟩

def unready (age : ℕ) (z : Latch) : Bool :=
  !(z.receiving && (decide ((z.port false).atAge ≤ age) && decide ((z.port true).atAge ≤ age)))

/-- A stopped receiver before the first permitted stop or a future
receipt belongs to an earlier epoch. Preserve all legitimate offers. -/
def armedHear (mode : Reading) (age : ℕ) (z : Latch) (arrive : Bool → Offer) : Latch :=
  if mode == .guarded && (decide (1024 ≤ s.plan.K) && (decide (age ≤ 4*s.Q) && unready age z)) then {} else hear s mode age z arrive

def transfer (o : Orders) (dst : ℕ) (z : Option Ref) :=
  match z with
  | none => o
  | some r => o.pair dst r.1 r.2

/-- In literal mode read the old mask on the other subscript
of 19.4, including its parallel overwrite on the stop call.
Here j is the observed side, and the travel index is !j.
Guarded mode masks the actual side at freeze. Canonical
vacancy is represented by the all-zero codeword. -/
def getSide (mode : Reading) (age : ℕ) (old : Latch) (arrive : Bool → Offer)
    (o : Orders) (j : Bool) : Orders :=
  if !old.receiving || decide (s.compute ≤ age) then o else
  if mode == .guarded && stop s mode age old then
    let p := candidate s mode age (old.port j)
    if p.age.isNone || mask s p then
      (o.constant (Slot.retrieved j) false).constant (Slot.received j) false
    else o
  else
    let p := transfer o (Slot.received j) (arrive j).pay
    if mode == .literal && mask s (old.port (!j)) then p.constant (Slot.retrieved j) false
    else transfer p (Slot.retrieved j) (arrive j).util

def getBoth (mode : Reading) (age : ℕ) (old : Latch) (arrive : Bool → Offer)
    (o : Orders) : Orders :=
  getSide s mode age old arrive (getSide s mode age old arrive o false) true

end Gacs.Paper.Uniform.Live

