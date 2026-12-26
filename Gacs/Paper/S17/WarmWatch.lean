module

public import Gacs.Paper.S17.WarmArea

/-! §17.2. The five-period guard prices every read of an actual warm service attempt. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s}

/-- The charge permits delayed Purge or a restarted physical
service attempt. No billing beyond the final observation. -/
theorem watch_open (va : v ≤ a) :
    v+20*j.s.high+3*j.s.high ≤ purged j.A a := by
  rw [add_assoc,←add_mul]
  exact add_le_add va (mul_le_mul_of_nonneg_right (by norm_num : (20:Time)+3 ≤ 5700) zero_le)

theorem watch_ready (va : v ≤ a) : v+200*j.s.high ≤ purged j.A a :=
  add_le_add va (mul_le_mul_of_nonneg_right (by norm_num : (200:Time) ≤ 5700) zero_le)

theorem observation_starts (va : v ≤ a) : v+200*j.s.high ≤ j.observeAt a r := by
  have first : v+200*j.s.high ≤ purged j.A a :=
    add_le_add va (mul_le_mul_of_nonneg_right (by norm_num : (200:Time) ≤ 5700) zero_le)
  exact (first.trans (le_self_add.trans after_rounds)).trans le_self_add

theorem watch_attempt (hit : e.impact v) (length : v+60000000*j.s.high < e.v)
    (va : v ≤ a) (fin : j.warmEnd a r ≤ v+60000000*j.s.high) :
    j.watchedRow e.y (purged j.A a) (j.warmEnd a r) := by
  have clean := e.healing_area hit length
  have warm : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have start := watch_open (j:=j) va
  have ok : 3*j.A.M.P.upper ≤ purged j.A a := le_add_self.trans start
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
