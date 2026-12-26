module

public import Gacs.Paper.Uniform.LiveSwitch

/-! §§18–19. One argument transfer circuit for the physical base and its simulated copies. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Twelve
noncomputable section

structure Geometry where
  base : ℕ
  stem : ℕ
  word : ℕ
  deriving DecidableEq

def Geometry.reach (g : Geometry) := g.base + 3*g.word
def Geometry.slot (g : Geometry) := 6*g.reach
def Geometry.duration (g : Geometry) := 3*g.word*g.slot

/-- Pure old pins at one address. Argument lanes are aligned
at zero. AdjCol has been decoded at each required address. -/
structure Pins where
  data : ℕ → Bool
  adj : Bool → Bool
  left : Bool
  held : Bool

/-- At the color address the argument lanes show the physical
color of the reader's own cell. A side is painted only through
an open contact, so a hidden side keeps its zero. -/
def Pins.brush (p : Pins) (here hue : Bool) : Pins :=
  {p with data := fun j => if here then
    hue && (if j = 0 then p.adj false else if j = 1 then true else p.adj true) else p.data j}

namespace Geometry
variable (g : Geometry)

def middle (k : ℕ) := k*g.slot + 3*g.reach
abbrev stamp (a t : ℕ) :=
  g.base ≤ a ∧ a < g.reach ∧ t = g.middle (a-g.base)

def tap (k : ℕ) (p : Pins) : Bool :=
  let i := k%g.word
  let j := k/g.word
  if i ≤ g.stem then
    if j = 0 then p.data 0 else if j = 1 then p.data 1 else p.data 2
  else if j = 1 ∧ i = g.stem+1 then p.adj false
  else if j = 1 ∧ i = g.stem+2 then p.adj true
  else false

def relay (a t : ℕ) (p : Pins) : Bool :=
  let k := t/g.slot
  if a = k%g.word then g.tap k p else p.left

def move (a t : ℕ) (p : Pins) : Bool × Bool :=
  let b := g.relay a t p
  (b,if g.stamp a t then b else p.held)

theorem capture {k : ℕ} (h : k < 3*g.word) (p : Pins) :
    (g.move (g.base+k) (g.middle k) p).2 = g.relay (g.base+k) (g.middle k) p := by
  have e : g.stamp (g.base+k) (g.middle k) := by
    unfold stamp reach
    rw [Nat.add_sub_cancel_left]
    omega
  simp only [move,ite_eq_left e]

theorem later {k t : ℕ} (h : g.middle k < t) (p : Pins) :
    (g.move (g.base+k) t p).2 = p.held := by
  simp only [move]
  apply ite_eq_right
  unfold stamp
  rw [Nat.add_sub_cancel_left]
  omega

theorem endAt {k : ℕ} (h : k < 3*g.word) : g.middle k < g.duration := by
  have b : 0 < g.reach := by unfold reach; omega
  have a := Nat.mul_le_mul_right g.slot h
  rw [Nat.succ_mul] at a
  unfold middle duration slot at *
  omega

end Geometry

end
end Gacs.Paper.Uniform.Live.Desk
