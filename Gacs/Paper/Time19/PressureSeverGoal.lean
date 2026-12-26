module

public import Gacs.Paper.Time19.PressureAgeSpan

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

variable {g : Goal} {e : Round g}

def markedAt (e : Round g) (y a : ℤ) (t : Time) :=
  (e.j.data y t).kind = .germ ∧ (e.j.data y t).core.val.addr.val = a

/-- The cell with address a has been lost between the dates s and b. -/
def Expelled (e : Round g) (y a : ℤ) (s : ℕ) (b : Time) :=
  ∃ (k : ℕ) (q : Time), s ≤ k ∧ q < (↑(k+1:ℕ):Time) ∧ (↑(k+1:ℕ):Time) ≤ b ∧
    (∀ t, q ≤ t → t ≤ k → e.j.h y t = e.j.h y k) ∧ e.j.h y q = e.j.h y k ∧ markedAt e y a q ∧
    Follows (sight e.j y q) (e.j.data y (↑(k+1:ℕ))) ∧
    timerOut (sight e.j y q) = none ∧ ¬markedAt e y a (↑(k+1:ℕ))

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
