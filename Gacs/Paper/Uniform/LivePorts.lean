module

public import Gacs.Paper.Uniform.LiveWork

/-! Narrow subtracks of 19.1–7. The code circuit sees one bit
per colocated box, with named old scalar terminals outside the
bank. Only the two decoded adjacency bits and a staging bit for
Cpt.Input are writable terminals. This interface never reads a
bit of a wide bank into a scalar input. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live

namespace Ribbon
def cpt := 128
def rand := 129
def color := 130
def adj (j : Bool) := 131+j.toNat
def arg (j : Bool) := 133+j.toNat
def input := 135
def count := 136
def stored (a : ℕ) := decide (a < Slot.boxes ∨ 133 ≤ a ∧ a < count)
end Ribbon

structure Rows where
  wide : Orders := {}
  narrow : Orders := {}

abbrev Thread := ℕ → Bool

structure Terminals where
  digit : Bool
  sample : Bool
  color : Bool
  side : Bool → Bool

def feed (m : Thread) (x : Terminals) : Thread := fun a =>
  if Ribbon.stored a then m a
  else if a == Ribbon.cpt then x.digit
  else if a == Ribbon.rand then x.sample
  else if a == Ribbon.color then x.color
  else if a == Ribbon.adj false then x.side false
  else if a == Ribbon.adj true then x.side true
  else false

/-- Identity means no additional assignment. A supplied
codec row can only select ordinary local and peer gates.
The enclosing schedule alone can touch bulk payload. -/
def merge (base circuit : Orders) : Orders :=
  { base with
    move := fun m =>
      match circuit.move m,circuit.action m with
      | some x,_ => some x
      | none,.keep => base.move m
      | none,_ => none
    action := fun m =>
      match circuit.action m with
      | .keep => base.action m
      | x => x }

end Gacs.Paper.Uniform.Live
