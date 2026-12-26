module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CorridorCover
public import Gacs.Paper.Frontier.CorridorGoal
public import Gacs.Paper.Frontier.CorridorInk
public import Gacs.Paper.Time19.PressureTrioWakeGoal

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

theorem retires {s : Level} {i : Input (Control.S s)} {v : D s} (act : Follows i v)
    (germ : i.center.2.kind = .germ) (out : timerOut i = none) :
    v.kind = .latent ∧ v.death.dying = true := by
  have held : change i = retired i i.center.2.death := by
    rw [change,ite_eq_right (by rw [germ]; decide),ite_eq_right (by rw [germ]; decide),living,out]
  have off : v.kind = .latent := by rw [act.kind,held];rfl
  refine ⟨off,?_⟩
  obtain ⟨_,eq⟩ := act.on (by rw [off];decide)
  rw [eq,put_death]
  change (change i).death.dying = true
  rw [held]
  change i.center.2.death.dying = true
  have zero := (timerDue out).2
  rw [Fourteen.left] at zero
  have base : p₁ = 132 := rfl
  split at zero
  · assumption
  omega

end Trio

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
