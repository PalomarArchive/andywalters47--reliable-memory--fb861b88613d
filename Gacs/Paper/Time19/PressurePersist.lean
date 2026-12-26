module

public import Gacs.Paper.Time19.PressureExposure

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

variable {s : Level} {i : Input (Control.S s)} {r : Bool} {L : ℕ}
  {a b : Sprout s} {d : D s}

theorem carry (step : Follows i d) (old : i.center.2.kind = .germ)
    (timer : timerOut i ≠ none) (cut : ¬ending i) :
    d.kind = .germ := by
  obtain ⟨v,t⟩ := Option.ne_none_iff_exists'.mp timer
  rw [step.kind,change,ite_eq_right (fun h => Kind.noConfusion (old.symm.trans h)),
    ite_eq_right (fun h => Kind.noConfusion (old.symm.trans h)),living,t]
  dsimp only
  rw [ite_eq_right cut]
  exact old

variable {g : Goal} {e : Round g}
variable {q : Time} {n : ℕ}

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
