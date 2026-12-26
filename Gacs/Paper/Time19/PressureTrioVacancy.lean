module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CorridorCover
public import Gacs.Paper.Frontier.CorridorGoal
public import Gacs.Paper.Frontier.CorridorInk
public import Gacs.Paper.Time19.PressureTrioFirstReceiver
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

theorem firstInput (seed : Seeded) (space : near (installed g).plan e.j.n e.x y)
    (paid : b ≤ e.stop) (born : Ten.birth e.j.M.L e.j.h y b) :
    switch e.j.h y b ∧ Control.firstRead (e.j.data y b) := by
  have checks := dayGuard e.waiting.1 space.inside ((paid.trans e.time).trans le_self_add)
  constructor
  · obtain ⟨v,m,n⟩ := born.2
    exact .inr ⟨v,m,fun eq => n (eq ▸ born.1)⟩
  rcases le_or_gt b e.j.M.P.upper with early|late
  · exact seed g e.j y b early checks born
  exact Stage.initialized (Stage.late_valid late checks born) born

end Trio

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
