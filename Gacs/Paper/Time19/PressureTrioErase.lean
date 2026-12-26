module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CorridorCover
public import Gacs.Paper.Frontier.CorridorGoal
public import Gacs.Paper.Frontier.CorridorInk
public import Gacs.Paper.Time19.PressureTrioFirstReceiver
public import Gacs.Paper.Time19.PressureTrioVacancy
public import Gacs.Paper.Time19.PressureTrioWake
public import Gacs.Paper.Time19.PressureTrioWakeGoal
public import Gacs.Paper.Time19.PressureTrioWins

@[expose] public section

-- kept: only what the growth proof uses
namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
namespace Trio
variable {g : Goal} {e : Round g} {c z : ℤ}
variable {a b q u t : Time} {i w : Address e.j.s} {k n : ℕ}
variable {h m : ℕ} {v : ℕ → ℕ}
variable {d : Duel (installed g).plan e.j.n e.x} {U : Option Bool → ℕ}
variable {x y : ℤ} {r bit : Bool}

end Trio

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
