module

public import Gacs.Paper.Time19.PressureRimPort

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
variable {c z : ℤ} {i k : Address e.j.s} {a b q t u : Time} {r : Bool}

theorem updateDir {s : Level} {v : Input (Control.S s)} {x : D s} (step : Follows v x)
    (old : v.center.2.kind = .germ) (on : x.kind = .germ) : x.dir = dirStep v := by
  have alive : v.center.2.kind.live := by simp [old,Kind.live]
  have live : x.kind.live := by simp [on,Kind.live]
  obtain ⟨w,eq⟩ := step.on live.1
  have fixed : continuing v (change v) := ⟨alive,step.kind ▸ live⟩
  rw [eq]
  change (put _ _).sprout.dir = _
  rw [put_sprout]
  exact ite_eq_left fixed

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
