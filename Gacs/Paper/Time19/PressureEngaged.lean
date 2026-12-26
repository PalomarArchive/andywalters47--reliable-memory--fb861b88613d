module

public import Gacs.Paper.Time19.PressureThroughMax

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
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem Stamp.persist {a d R : ℕ} {f : ℕ → ℕ} (after : a ≤ d)
    (before : d < (Stamp.series R f a).limit) (gate : (Stamp.series R f a).gate ≤ a+1) :
    Stamp.series R f d = Stamp.series R f a := by
  induction d,after using Nat.le_induction with
  | base => rfl
  | succ n paid ih =>
    rw [Stamp.series,ih ((Nat.lt_succ_self _).trans before),Stamp.later,
      ite_eq_right (show n+2 ≠ (Stamp.series R f a).gate by omega),Stamp.roll,
      ite_eq_right before.ne]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
