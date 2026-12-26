module

public import Cont.Siteage
public import Cont.Budget

/-! **After a hit on a row of young claims all claims are young again**, up to a small part of the period. The few claims of other ages
die out (`Tint.few`), also while arms near them are still converted. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k c : ℤ} {a e w r : ℕ}

/-- The time in which the few claims die out. -/
def scarN (j : Stage p d) : ℕ := 6*highN j.s+1000000000*(j.s.Q*highN j.s)

theorem lag_count (j : Stage p d) {n q : ℕ} (h : n ≤ q*highN j.s) : n/lagN j.s ≤ 5*q := by
  have pos := lag_pos j.s
  have rat := ratio j.s
  have H0 := highN_pos j
  have : highN j.s ≤ 5*lagN j.s := by unfold lagN; omega
  rw [Nat.div_le_iff_le_mul_add_pred pos]
  calc n ≤ q*highN j.s := h
    _ ≤ q*(5*lagN j.s) := Nat.mul_le_mul_left q this
    _ = lagN j.s*(5*q) := by ring
    _ ≤ _ := Nat.le_add_right _ _

end
end Gacs.Paper.SteadyBirth
