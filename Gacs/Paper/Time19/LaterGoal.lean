module

public import Gacs.Paper.Time19.ClockCopy

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

/-- The first entry i at the specified age, followed by two occupied switches
k and t and the invocation y reading the random source supplied at t. -/
structure Later {g : Goal} (j : Stage (installed g) g.val) (o : ℤ) (lo hi : Time)
    (i : ℕ) (k t y : Time) : Prop where
  anchor : Caught j o lo hi i
  first : Seven.nextSwitch j.h o i k
  second : Seven.nextSwitch j.h o k t
  read : Seven.nextSwitch j.h o t y
  stop : y ≤ hi
  date : level j o i = pulse j.s
  reload : left j o i = 132
  one : level j o k = pulse j.s ∧ left j o k = 131
  two : level j o t = pulse j.s ∧ left j o t = 130

def Reload : Prop :=
  ∀ g (j : Stage (installed g) g.val) o lo hi pivot, Stretch j o lo hi pivot →
    ∃ i k t y, Later j o lo hi i k t y

def HoldLater : Prop :=
  ∀ g (j : Stage (installed g) g.val) o lo hi pivot i k t y, Stretch j o lo hi pivot →
    Later j o lo hi i k t y → Kept j o lo hi (SelfOrg.bitAt (installed g).orbit j.n o j.w t)

def WorkLater : Prop :=
  GClock → ∀ g (j : Stage (installed g) g.val) (e : j.Task) lo hi,
    j.startBirth → Fresh g e → Occupied g e → Trail g e lo hi →
    ∃ i, SignalAt g e lo i ∧
      InstalledAt g j.trial j.n e.x j.w e.v (i+delay (installed g).plan j.n)

def ActualLater : Prop := GClock → Dispatch → Seeded → Target
end
end Gacs.Paper.Frontier.Time19
