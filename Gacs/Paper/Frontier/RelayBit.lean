module

public import Gacs.Paper.Uniform.LivePorts
public import Gacs.Paper.Uniform.LiveSystematic
public import Gacs.Paper.Uniform.LiveMask

/-! §19.3, p.187. An isolated majority read of three separated copies
of AdjCol inside the existing adjacency job. Two age-staggered sweeps
carry the two side values to the middle. The middle combines them
with its local tag. The return sweep spreads that one bit by age 6Q.
One scratch register per side, namely its existing result register. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.RelayVote
open Twelve

def gate (q i t x a : ℕ) : Act :=
  let src : Ref := (none,x)
  let l : Ref := (some false,a)
  let r : Ref := (some true,a)
  let hold := Act.copy (none,a)
  if 2*i < q then
    if t = q+2*i then (if 4*i ≤ q then .copy src else .copy l)
    else if t+2*i = 6*q then .copy r else hold
  else if 2*i < q+2 then
    if t = 2*q+4 then .vote l src r else hold
  else if t+2*i = 3*q then (if 3*q ≤ 4*i then .copy src else .copy r)
  else if t = 4*q+2*i then .copy l else hold

/-- A pass loads its side argument from the voted row; every other job reads its own input. -/
def rail (u : Need) : ℕ :=
  if 4 ≤ u.output.number then 2*(21+u.output.number) else Systematic.pin u.input

/-- The first copy as input asks for the local majority of the three. -/
def tallies (u : Need) : Prop := u.input.number = 0 ∧ u.input.slot = Slot.flagCheck 0
instance (u : Need) : Decidable (tallies u) := inferInstanceAs (Decidable (_ ∧ _))

def ballot : Act :=
  .vote (none,2*Slot.flagCheck 0) (none,2*Slot.flagCheck 1) (none,2*Slot.flagCheck 2)

def operation (u : Need) : Act :=
  if tallies u then ballot
  else gate u.level.Q u.addr.toNat u.age (rail u) (Systematic.pin u.output)

def write (u : Need) : Orders :=
  ({} : Orders).act (Systematic.pin u.output) (operation u)

end Gacs.Paper.Uniform.Live.RelayVote
