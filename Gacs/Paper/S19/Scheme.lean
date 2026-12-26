module

public import Gacs.Paper.S19.Separation

/-! Consumer F to E. Install the §19.5
reader at every adjacent scale, with
the same §10 timing and all histories
obtained by decoding the physical path. -/

@[expose] public section

namespace Gacs.Paper.Nineteen

open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom}

def atLevel (b : Bottom) (n : ℕ) : Level := ⟨b.plan,n⟩

structure Scheme (b : Bottom) where
  levels : Floors b
  read : ∀ n, Reader (atLevel b n) (floorAt levels n) (floorAt levels (n+1))

def scheme (q : Scheme b) : Orbit b where
  levels := q.levels
  decode n := decoded (q.read n)

variable (q : Scheme b) (w : Sample b)

/-- Every actual upper letter passes through the same conflict
check after the most recent history reading and damage override. -/
theorem next_history (n : ℕ) :
    hist (scheme q) (n+1) w = decoded (q.read n) (hist (scheme q) n w) := rfl

/-- All histories of this scheme are
constant on each physical row interval.
Nothing is assumed about the path law. -/
theorem grid (n : ℕ) : discrete (hist (scheme q) n w) := by
  induction n with
  | zero => exact held_discrete _
  | succ n ih => exact decoded_grid (q.read n) _ ih

/-- The rule for the upper damage bit
realizes the simulation's precise damage
map at every adjacent pair. -/
theorem recorded (n : ℕ) : propagate (scheme q) n w := damage_eq (q.read n) _

/-- Every upper history is regular, including paths entirely
outside the guarded computation episodes. -/
theorem upper_regular (n : ℕ) :
    Regular (layer (scheme q) (n+1)).L.vacancy (B b.plan.R (n+1)) (hist (scheme q) (n+1) w) :=
  regular (q.read n) _ (grid q w n)

end
end Gacs.Paper.Nineteen
