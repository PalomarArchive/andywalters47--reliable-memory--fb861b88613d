module

public import Gacs.Paper.Uniform.LiveBank23
public import Gacs.Paper.Uniform.LivePace
public import Gacs.Paper.Uniform.LiveSign23

@[expose] public section

/- What a guarded pre-Compute member call does with an arriving packet. The
scalar pair and the wide packet follow ONE rule, so they cannot part company.
`sign j` is signal E on side j: without it every arrival is a blank. -/
namespace Gacs.Paper.Uniform.Live.Deck23
open Twelve

/-- Side j is fed by the lane travelling !j. -/
def call (s : Level) (v : Ten.Input View) (j : Bool) : Pace23.Call :=
  Pace23.physical s (ports v View.card) (!j) true

def carry (v : Ten.Input View) (j : Bool) : Mutation → Seal23.Pair
  | .move a src => ⟨(v.side j).old.narrow (Slot.box src false),(v.side j).old.narrow (Slot.box src true),a.adj⟩
  | _ => ⟨false,false,false⟩

def tap (s : Level) (v : Ten.Input View) (sign : Bool → Bool) : Seal23.Tap := fun j =>
  if sign j then (call s v j).tap.map (fun w => carry v j w.data) else some ⟨false,false,false⟩

def zero (o : Orders) (j : Bool) : Orders :=
  (o.constant (Slot.retrieved j) false).constant (Slot.received j) false

def wide (o : Orders) (j : Bool) (w : Pace23.Move) : Orders :=
  Pace23.tapPair (!j) (Slot.received j) (Pace23.tapPair (!j) (Slot.retrieved j) o w.data) w.pay

/-- The wide twin of Seal23.receive, branch for branch. -/
def bank (s : Level) (v : Ten.Input View) (sign : Bool → Bool) (reset listen : Bool) (o : Orders) (j : Bool) : Orders :=
  if !v.center.old.latch.receiving then o
  else if reset then zero o j
  else if listen then
    if sign j then (match (call s v j).tap with | none => o | some w => wide o j w) else zero o j
  else o

/-- Lane traffic without taps. -/
def lanes (s : Level) (v : Ten.Input View) (o : Orders) : Orders :=
  [false,true].foldl (fun u k => [false,true].foldl (fun w l =>
    let c := Pace23.physical s (ports v View.card) k l
    (c.edit .pay).write k l .pay ((c.edit .util).write k l .util w)) u) o

/-- The filter: my own old landing bit of the lane that feeds side j. -/
def heard (v : Ten.Input View) (j : Bool) : Bool := Sign23.lit (ports v View.card).center (!j) true

/-- First command stage of a guarded call. -/
def stage (s : Level) (v : Ten.Input View) : Orders :=
  let h := v.center.head
  let o := lanes s v {}
  if h.member && decide (h.age < s.compute) then
    let b := bank s v (heard v) (Seal23.resetting s h.age) (Seal23.listening s h.age)
    b (b o false) true
  else o

/-- The stored mail with signal E in the age marker. -/
def rack (s : Level) (v : Ten.Input View) (same : Bool) : Rack := fun k l f =>
  let i := ports v View.card
  Sign23.stampIt (Sign23.bit s i same k l) f (Pace23.sent s i k l f)

end Gacs.Paper.Uniform.Live.Deck23
