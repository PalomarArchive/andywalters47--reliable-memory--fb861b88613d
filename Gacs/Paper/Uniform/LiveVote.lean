module

public import Gacs.Paper.Uniform.LivePost
public import Gacs.Paper.Uniform.EvalPlaces

/-! I → F. 19.5–7. The six scalar outputs are broadcast
independently from real output coordinates. Each address keeps
its three command digits. Each round broadcasts its own
command before the final vote. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Twenty Frontier
open Template.Eval (Lane)

structure Clock where
  round : ℕ
  tick : ℕ
  unit : ℕ
  computing : Bool
  closing : Bool
  deriving BEq, Repr, Inhabited

def clock (s : Level) (age : ℕ) : Clock :=
  let span := s.compute / 3
  let work := age - s.compute
  ⟨work/span,work%span,span/4,decide (s.compute ≤ age ∧ age < s.process),
    decide (age+1 = s.process)⟩

def Clock.capture (c : Clock) (r : ℕ) :=
  c.computing && c.round == r && decide (3*c.unit+1 < c.tick)

/-- The quotient may leave one or two spare clock ticks
after all three rounds. They are not a fourth repetition. -/
def Clock.tail (c : Clock) :=
  c.computing && c.round == 2 && decide (3*c.unit+1 < c.tick)

def Clock.reset (c : Clock) := c.computing && c.tick == 2*c.unit
def Clock.march (c : Clock) :=
  c.computing && decide (2*c.unit+1 < c.tick ∧ c.tick < 3*c.unit)

abbrev Six := Lane → Bool
abbrev Panel := Fin 3 → Six

/-- The outgoing scalar command is exposed by the same bus
layout as the upper computation carried on this colony. -/
def simulated (s : Level) (aux : ℕ) : Bus s :=
  ⟨Binary.width s.next,aux,Eleven.portion s.plan s.next.n⟩

def payloadStart (s : Level) (aux : ℕ) := 1 + Binary.width s.next + aux + 3

structure Votes where
  localBits : Panel := fun _ _ => false
  command : Fin 3 → Bool := fun _ => false
  joined : ℕ := 0
  broadcast : ℕ := 0
  order : ℕ := 0

structure Terminal where
  old : Votes
  digit : Bool
  addr : ℤ
  age : ℕ

def majority (a b c : Bool) := (a && b) || (a && c) || (b && c)
def elect (p : Fin 3 → Bool) := majority (p 0) (p 1) (p 2)

def vacant (p : Six) := !(p (.kind 0) || p (.kind 1) || p (.kind 2))

def decision (v : Votes) : Control.Decision :=
  ⟨elect (fun r => vacant (v.localBits r)),fun j => elect (fun r => v.localBits r (.ask j)),
    elect (fun r => v.localBits r .ink)⟩

def vote (s : Level) (x : Terminal) (previous : Control.Decision) :=
  if (clock s x.age).closing then decision x.old else previous

def marker (s : Level) (l : Lane) :=
  1 + Template.Eval.offset (min s.Q (Binary.width s.next))
    (min s.Q (Binary.head s.next).width) l

def fromBit (i : Ten.Input Terminal) (address : ℕ) (source : Bool)
    (read : Votes → Bool) : Bool :=
  if i.center.addr == (address:ℤ) then source
  else read (i.side (decide (i.center.addr < address))).old

/- §19.7. Gather three independent command words before voting.
The final broadcast never feeds a damaged stored bit to all three ballots. -/
namespace RoundCast
def bank (r : Fin 3) (v : Votes) : ℕ :=
  if r = 0 then v.joined else if r = 1 then v.broadcast else v.order

/-- Use actual whole-word agreement first. Retain the low command
tag in the absence of agreement on the upper bits. -/
def vote (a b c : ℕ) : ℕ :=
  if a = b then a else if a = c then a else if b = c then b
  else if a%4 = b%4 then a else if a%4 = c%4 then a else if b%4 = c%4 then b
  else if 2 ≤ a%4 then a else b

def choose (v : Votes) := vote v.joined v.broadcast v.order

def place (q : ℕ) (c : Clock) (a : ℤ) := 3*c.unit + 4*q + 2*a.toNat
def done (q : ℕ) (c : Clock) := 3*c.unit + 14*q

def cast (s : Level) (aux : ℕ) (i : Ten.Input Terminal) (r : Fin 3) :=
  let x := i.center
  let c := clock s x.age
  let head := payloadStart s aux
  let width := (simulated s aux).orderBits
  let here := bank r x.old
  let there := fun j => bank r (i.side j).old
  if c.capture r.val then
    if c.tick < place s.Q c x.addr then
      if (head:ℤ) ≤ x.addr ∧ x.addr < (head + width : ℕ) then
        x.digit.toNat + 2 * (there true % 2^(width-1))
      else here
    else if c.tick < done s.Q c then
      if x.addr == (head:ℤ) then here else there (decide (x.addr < head))
    else here
  else here

def write (s : Level) (aux : ℕ) (i : Ten.Input Terminal) :=
  if (clock s i.center.age).closing then choose i.center.old else cast s aux i 2

end RoundCast

def collect (s : Level) (aux : ℕ) (i : Ten.Input Terminal) : Votes :=
  let x := i.center
  let c := clock s x.age
  { localBits := fun r l =>
      if c.capture r.val then
        fromBit i (marker s l) x.digit (fun z => z.localBits r l)
      else x.old.localBits r l
    command := fun r => if c.capture r.val then x.digit else x.old.command r
    joined := RoundCast.cast s aux i 0
    broadcast := RoundCast.cast s aux i 1
    order := RoundCast.write s aux i }

/-- The distributed encoded vote uses all three old banks.
The high and low bands are independent. -/
def hold (s : Level) (age : ℕ) (o : Orders) :=
  if (clock s age).closing then
    o.majority Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)
  else o

end Gacs.Paper.Uniform.Live

