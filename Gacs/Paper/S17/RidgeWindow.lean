module

public import Gacs.Paper.S17.RidgeNeighbor
public import Gacs.Paper.S17.WarmWatch

/-! §17.2. Both sites of an actual grant are inside the physical test window. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace RecoveryWindow
variable {e : j.RecoveryWindow} {u : Time}

/-- A recipient or donor next to the strike is tested at every
date needed by §14.18 even before the formal Purge budget ends.
The first three extra dwells pay for the pending commands. -/
theorem watch_return (hit : e.impact v) (length : v+60000000*j.s.high < e.v)
    (va : v+23*j.s.high ≤ u) (fin : t ≤ v+60000000*j.s.high) :
    j.watchedRow e.y u t := by
  have clean := e.healing_area hit length
  have warm : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have start : v+20*j.s.high+3*j.s.high ≤ u := by
    rw [add_assoc,←add_mul,show (20:Time)+3=23 by norm_num]
    exact va
  have ok : 3*j.A.M.P.upper ≤ u := le_add_self.trans start
  intro k on
  refine ⟨ok,?_⟩
  intro y near w back speed
  have prior : v+20*j.s.high < w :=
    lt_of_add_lt_add_right (start.trans_lt back)
  apply clean.testedAt warm _ (prior.trans_le le_self_add) (speed.trans fin)
  have lower : (0:ℤ) ≤ (k:ℤ)*j.M.B := by positivity
  have upper : (k:ℤ)*j.M.B ≤ (j.s.Q:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast on.le) (by positivity)
  rw [add_mul]
  rcases near with rfl | ⟨u,rfl⟩
  · unfold Seventeen.baseAt
    rw [Set.mem_Icc,show j.A.M.B=j.M.B from rfl]
    omega
  unfold Gap15.near Seventeen.baseAt Ten.shift
  rw [Set.mem_Icc,show j.A.M.B=j.M.B from rfl]
  cases u <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega


end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
