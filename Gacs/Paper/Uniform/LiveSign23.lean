module

public import Gacs.Paper.Uniform.LivePace

@[expose] public section

/- Signal E. One fresh bit per lane in the age marker's unused adjacency place.
`same` is the caller's word that a live cell kept its address in this call.
The three causes are exactly the ones Signal23.reason allows. -/
namespace Gacs.Paper.Uniform.Live.Sign23
open Twelve

/-- Position along travel d, zero at the rear end of the colony. -/
def coord (s : Level) (d : Bool) (z : ℤ) : ℤ := if d then z else (s.Q:ℤ)-1-z

def lane (s : Level) (l : Bool) (a : ℤ) : Bool :=
  if l then decide (1-(s.Q:ℤ) ≤ a ∧ a ≤ (s.Q:ℤ)-1) else decide ((s.Q:ℤ)-1 ≤ a ∧ a ≤ 2*(s.Q:ℤ)-2)

def lit (c : Card) (d l : Bool) : Bool := (c.mail d l .age).any Stamp.adj

def cause (s : Level) (i : Ten.Input Card) (d l : Bool) : Bool :=
  let x := i.center.here
  let y := i.side (!d)
  let a := coord s d x.addr
  let b := coord s d y.here.addr
  let own := !l && (decide (a = (s.Q:ℤ)-1) && (x.member && safe s (some x.age)))
  let along := i.adjacent (!d) && (decide (b+1 = a) && (lane s l b && lit y d l))
  let cross := l && (decide (a ≤ 0) && (decide (a = 0 ∨ b = (s.Q:ℤ)-1) && (lane s false b && lit y d false)))
  own || (y.here.live && (along || cross))

def bit (s : Level) (i : Ten.Input Card) (same : Bool) (d l : Bool) : Bool :=
  same && (i.center.here.live && (lane s l (coord s d i.center.here.addr) && cause s i d l))

/-- Only the age marker's spare bit changes. -/
def stampIt (b : Bool) (f : Field) (a : Letter) : Letter :=
  if f == .age then a.map (fun z => {z with adj := b}) else a

end Gacs.Paper.Uniform.Live.Sign23
