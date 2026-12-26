module

public import Gacs.Paper.Time19.PressureBidHeld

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
variable {n : ℕ} {q : Time} {y : ℤ}

theorem marked.count {s : Level} {d : D s} (h : marked d) :
    ((report d.ends).val:ℤ) = population d.ends := by
  have yes := h.positive
  unfold report at yes ⊢
  split
  · rename_i ok
    exact Int.toNat_of_nonneg ok.1.le
  rename_i impossible
  rw [dite_eq_right impossible] at yes
  exact (Nat.lt_irrefl _ yes).elim

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
