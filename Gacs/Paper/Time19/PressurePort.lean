module

public import Gacs.Paper.Time19.PressurePathGoal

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
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}

theorem Heading.live (h : Heading j y r L t) : (j.data (donor j y r) t).kind.live := by
  have e : (j.data (donor j y r) t).kind = .germ := h.bids.1
  rw [e];decide

theorem Heading.on (h : Heading j y r L t) : j.present (donor j y r) t :=
  (p.present _ _).mpr h.live.1

theorem Receiver.on (h : Receiver j y r L t) : j.present y t := by
  apply (p.present _ _).mpr
  rcases h.occupied with c|c <;> rw [c] <;> decide

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
