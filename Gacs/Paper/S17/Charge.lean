module

public import Gacs.Paper.S17.Rims

/-! Lemma 17.2 → §20.2. Count every attempted 14.7
clearance and every paid 14.20 response. The passive rim of
an interior loss can wait through all Δ repairs. At a lost end
each newly created tip has its own clock. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
variable {s : Level} {S D : Type} (A : Scene s S D) (a : Time)

def rounds (i : ℕ) := a+(i:Time)*(2174*A.M.P.upper)

def preparedAt (i : ℕ) := rounds A a i+4*A.M.P.upper
def testedUntil (i : ℕ) := stepEnd A (preparedAt A a i)

/-- Clear the stale history for four periods before the
ordinary 1902-period service interval. The remaining 268
periods test that the tip cannot have been marked or blocked. -/
theorem advance_clock (i : ℕ) :
    rounds A a (i+1) = testedUntil A a i + 268*A.M.P.upper := by
  simp only [rounds,stepEnd,preparedAt,testedUntil,Nat.cast_succ]
  ring

/-- All earlier deadlines are bounded by all later ones. -/
theorem earlier {i j : ℕ} (k : i ≤ j) : rounds A a i ≤ rounds A a j :=
  add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast k) zero_le) _

def purged := a+5700*A.M.P.upper

def sewnAt (r : Rims s) :=
  rounds A (purged A a) r.length + 2772*A.M.P.upper + 160*A.M.P.upper

/-- The calendar includes 21 serial Purge windows of 266
dwells and 114 preliminary dwells. The initial cleaning bound
is charged here separately from proving Purge applicable. -/
theorem cost_formula (r : Rims s) :
    sewnAt A a r = a+((21*266+114:Time)+r.length*2174+2772+160)*A.M.P.upper := by
  unfold sewnAt rounds purged
  ring

/-- All of 17.2 fits inside 100,000 upper periods, even when
the entire short end disappears. -/
theorem healing_budget (r : Rims s) : sewnAt A a r ≤ a+100000*A.M.P.upper := by
  have n : (r.length:Time) ≤ 42 := by
    have h : r.length ≤ 42 := r.ends
    exact_mod_cast h
  rw [cost_formula]
  apply add_le_add_right
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  calc
    _ ≤ ((21*266+114:Time)+42*2174+2772+160) := by gcongr
    _ ≤ _ := by norm_num

/-- A stationary rim facing a surviving opposite rim can wait
through every charged restoration plus settling and synchronization.
After the first partial dwell the slow marking countdown still
has a strict reserve. -/
theorem waiting_budget (r : Rims s) (l : 0 < r.L) (k : r.R < s.Q)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower) :
    sewnAt A a r + A.M.P.lower < a+Gap15.markDelay*A.M.P.lower := by
  have n : (r.length:Time) ≤ 21 := by
    have h : r.length ≤ 21 := r.middle l k
    exact_mod_cast h
  rw [cost_formula]
  have e₀ : ((21*266+114:Time)+r.length*2174+2772+160) ≤ 54286 := by
    calc
      _ ≤ ((21*266+114:Time)+21*2174+2772+160) := by gcongr
      _ ≤ _ := by norm_num
  rw [add_assoc]
  apply add_lt_add_right
  calc
    _ ≤ 54286*A.M.P.upper+A.M.P.lower :=
      add_le_add_left (mul_le_mul_of_nonneg_right e₀ zero_le) _
    _ = 27143*(2*A.M.P.upper)+A.M.P.lower := by ring
    _ ≤ 27143*(3*A.M.P.lower)+A.M.P.lower :=
      add_le_add_left (mul_le_mul_of_nonneg_left ratio zero_le) _
    _ = 81430*A.M.P.lower := by ring
    _ < _ := mul_lt_mul_of_pos_right (by norm_num [Gap15.markDelay]) A.M.P.pos

end
end Gacs.Paper.Seventeen
