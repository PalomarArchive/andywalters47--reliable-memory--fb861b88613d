module

public import Gacs.Paper.Time19.PressureTake
public import Gacs.Paper.S14.Recent

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section


namespace Pressure
open Control
open Ten (Input)

variable {p : Design} {δ : ℝ} (j : Stage p δ) (y : ℤ) (r : Bool)

/-- The actual adjacent donor, not an assumed reading from the target. -/
def donor := Ten.shift y r j.M.B

def tip (t : Time) := (j.data (donor j y r) t).sprout

def rear (t : Time) := ((sight j y t).side (!r)).2.sprout

structure Heading (L : ℕ) (t : Time) : Prop where
  reserve : 10*(tip j y r t).age.val + (j.s.plan.R+230)*(tip j y r t).size.val <
    10*(tip j y r t).stageEnd.val
  bids : germWants (tip j y r t) (!r)
  strong : L ≤ (tip j y r t).size.val
  bit : (tip j y r t).dominant = true
  clean : (j.data (donor j y r) t).death.dying = false

structure Receiver (L : ℕ) (t : Time) : Prop where
  occupied : (j.data y t).kind = .germ ∨ (j.data y t).kind = .latent
  flank : lower r L (rear j y r t) (tip j y r t)
  orders : (rear j y r t).wish r = .latent ∨ (rear j y r t).wish r = .germ
  passive : (j.data y t).kind = .germ →
    (j.data y t).sprout.age.val < j.s.U-1 ∧
    (10*(j.data y t).sprout.age.val + shiftCost (j.data y t).sprout <
      10*(j.data y t).sprout.stageEnd.val ∨ dwarf L (j.data y t).sprout) ∧
    (((j.data y t).sprout.color = (tip j y r t).color ∧
        (j.data y t).sprout.size.val < 5*j.s.Q) ∧
      (tip j y r t).addr.val ≠ (j.data y t).sprout.addr.val + sign r) ∧
    lower r L (j.data y t).sprout (tip j y r t)

/-- Current standing labels in an overlapping pair of stages. The recipient
conditions apply only if this face has not already been acquired. -/
structure Stand (L : ℕ) (a b : Time) : Prop where
  span : a + (4+responseCalls:Time)*j.s.high ≤ b
  endAt : b ≤ byFinish p.plan j.n + 3*j.s.high
  heads : ∀ t ∈ Set.Icc a b, Heading j y r L t
  receive : ∀ t ∈ Set.Icc a b, ¬won j y r a t → Receiver j y r L t

def FromStand : Prop :=
  ∀ (p : Design) (δ : ℝ) (j : Stage p δ) x y r L a b,
    LocalInput j.trial p.orbit j.n x j.w → inner p.plan j.n x y →
    inner p.plan j.n x (donor j y r) → Stand j y r L a b → won j y r a b

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
