module

public import Gacs.Paper.Time19.PressureStand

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

def need (L : ℕ) := (L+3)/4
def cost (s : Level) : Time := (4+responseCalls:Time)*s.high
def landing (s : Level) (y : ℤ) (r : Bool) (k : ℕ) := y - (k:ℤ)*sign r*s.B

/-- Each addition is an actual animation at the next physical site.
The next interval starts at that birth, not at the latest possible time. -/
inductive Chain {p : Design} {δ : ℝ} (j : Stage p δ) (y : ℤ) (r : Bool) (a : Time) :
    ℕ → Time → Prop where
  | nil : Chain j y r a 0 a
  | step {k t u v} : Chain j y r a k t → t < u → u < v → v ≤ t+cost j.s →
      entry j (landing j.s y r k) r u v → Chain j y r a (k+1) v

variable {g : Goal} {e : Round g}


end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
