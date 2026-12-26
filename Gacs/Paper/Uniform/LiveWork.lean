module

public import Gacs.Paper.Uniform.LiveCopy
public import Gacs.Paper.Uniform.LiveVote

/-! I → F. Calendar at the 19.1 coding boundary. A request
to the coding program is exposed as unfinished work. It is
not a lane instruction and supplies no answer or mailbox bit.
All ordinary copies and votes use the separate concrete bus. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve

inductive Track where
  | bank (slot start : ℕ)
  | cpt
  | adjacency (side : Bool)
  | adjArgument (side : Bool)
  | rand
  | color
  deriving Repr, BEq, Inhabited

def whole (slot : ℕ) := Track.bank slot 0

inductive Scope where
  | complement
  | payload (right : Bool)
  | adjacent (side : Bool)
  | result
  | random
  | color
  deriving Repr, BEq, Inhabited

/-- A pending 19.1 call. For payload, 'right' selects a half
of the data and the opposite half of parity. Local offsets are
relative to the start of the whole spread location. -/
structure Need where
  level : Level
  addr : ℤ
  age : ℕ
  scope : Scope
  decode : Bool
  input : Track
  output : Track

structure Task where
  leg : Option Leg := none
  assign : Orders → Orders := id
  pending : Option Need := none

def blank : Task := {}

def copy (l : Option Leg) : Task := {leg := l}
def assign (f : Orders → Orders) : Task := {assign := f}
def tally (dst r : ℕ) : Task := assign fun o => o.majority dst r (r+1) (r+2)

structure Visit where
  s : Level
  addr : ℤ
  setup : ℕ

namespace Visit
variable (v : Visit)

def code := (v.setup + 42) * v.s.Q
def gap := 120*v.s.Q

/-- The leading idle interval pays the full 24,000 ages of
Frontier.Stage.price_gap and two whole columns of skew. -/
theorem recovery : 24000 + 2*v.s.Q ≤ v.gap := by
  have h := (stages v.s).1
  unfold gap; omega

def work (k : Scope) (read : Bool) (a b : Track) (tick : ℕ) : Task :=
  {pending := some ⟨v.s,v.addr,tick,k,read,a,b⟩}

def payload (read : Bool) (a b : Track) (tick : ℕ) :=
  v.work (.payload (decide (v.code ≤ tick))) read a b (tick%v.code)

def comp (read : Bool) (a b tick : ℕ) := v.work .complement read (whole a) (whole b) tick

def place (slot : ℕ) := decide (slot*span v.s ≤ v.addr ∧ v.addr < ((slot+1)*span v.s:ℕ))

def point (start n : ℕ) := decide (start ≤ v.addr ∧ v.addr < (start+n:ℕ))

/-- The last operation of each repetition is the local
majority. Holding it for Q calls does not change its inputs. -/
def legalPeriod := 3*(v.gap + 2*v.code) + v.s.Q

def legalize (src age : ℕ) : Task :=
  let w := v.gap + 2*v.code
  let r := age / w
  let j := age % w
  if 3 ≤ r then tally src (Slot.check 0)
  else if j < v.gap then blank
  else if j < v.gap + v.code then v.comp true src Slot.decoded (j-v.gap)
  else v.comp false Slot.decoded (Slot.check r) (j-v.gap-v.code)

/-- Legalize both neighbors and home once, each with two
passes. The first quarter of every Compute repetition is
excluded. Every repetition then starts from freshly decoded
arguments and fresh adjacency observations. -/
def prepare (r tick : ℕ) : Task :=
  let first := 6*v.legalPeriod
  if r == 0 && decide (tick < first) then
    let n := tick / (2*v.legalPeriod)
    let src := if n == 2 then Slot.util else Slot.retrieved (n == 1)
    v.legalize src (tick%v.legalPeriod)
  else
    let time := tick - (if r == 0 then first else 0)
    let index := time / v.code
    let j := time % v.code
    if index == 0 then v.comp true Slot.util (Slot.arg 1) j
    else if 5 ≤ index then blank
    else
      let side := decide (3 ≤ index)
      if index % 2 == 1 then
        v.comp true (Slot.retrieved side) (Slot.arg (if side then 2 else 0)) j
      else v.work (.adjacent side) true (.adjacency side) (.adjArgument side) j

/-- The idle quarter before the first pass. For each side, vote the stored flag three times, each vote
spread over the colony and separated by a recovery gap, then keep the majority at every address. -/
def flags (tick : ℕ) : Task :=
  let w := v.gap + v.code
  let n := tick / w
  let j := tick % w
  let side := decide (4 ≤ n)
  if 8 ≤ n then blank
  else if j < v.gap then blank
  else if n % 4 = 3 then
    v.work (.adjacent side) true (whole (Slot.flagCheck 0)) (whole (Slot.flag side)) (j-v.gap)
  else v.work (.adjacent side) true (.adjacency side) (whole (Slot.flagCheck (n%4))) (j-v.gap)

/-- The committed random source has one extraction window,
independent of the three deterministic candidates. The output
still needs the wide encoder and an aligned physical draw. -/
def compute (c : Clock) : Task :=
  if !c.computing || decide (3 ≤ c.round) then blank
  else if c.tick < c.unit then (if c.round = 0 then v.flags c.tick else blank)
  else if c.tick < 2*c.unit then v.prepare c.round (c.tick-c.unit)
  else if 3*c.unit+2 ≤ c.tick ∧ c.tick < 3*c.unit+2+v.code then
    v.work .result false .cpt (whole (Slot.vote c.round)) (c.tick-(3*c.unit+2))
  else if c.round == 2 && decide (3*c.unit+2+v.code ≤ c.tick ∧
      c.tick < 3*c.unit+2+2*v.code) then
    v.work .random false .rand (whole (Slot.work 15)) (c.tick-(3*c.unit+2+v.code))
  else blank

end Visit
end Gacs.Paper.Uniform.Live
