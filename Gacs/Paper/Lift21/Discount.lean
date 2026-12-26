module

public import Gacs.Paper.Lift21.Survival
public import Gacs.Paper.S07.Toss

/-! C ← 21.11. Charge the union of up to four adverse choices within a growth attempt and retain half on all other paths. This is used by the joint bound on stalling. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Seven (Paths Process Region Draw Budget allocated onRow replace Toss)
variable {q : ℕ} {P : Seven.Wide.Noise q} {V : Region} {ι : Type}
  {I : Finset ι} {K : ι → Process q} {U : ι → Paths q → Region}

def half := ENNReal.ofReal (1/2)
def ticket := ENNReal.ofReal (9/16)
/-- The most that either side of a physical coin may cost. -/
def coin := ENNReal.ofReal (1/2+1/4096)
def charge (k : ℕ) := 1 - half * (1 - ticket)^k
def discount (I : Finset ι) (K : ι → Process q) : Process q :=
  fun n w => 1 - half * rest I K n w

/-- The stake reserved even on a successful growth attempt is at most one. -/
theorem half_le : half ≤ 1 := by
  exact ENNReal.ofReal_le_one.mpr (by norm_num)

/-- Four observations at the charged bias give the price needed by 21.11. -/
theorem charge_four : charge 4 ≤ ENNReal.ofReal (63/64) := by
  have e : ENNReal.ofReal (1 - 1/2 * (1-9/16)^4) = charge 4 := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_sub _ (by norm_num),
      ENNReal.ofReal_one]
    rfl
  rw [← e]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- A trial has a half-unit backstop on every path including interruption. -/
theorem discount_floor (I : Finset ι) (K : ι → Process q) (n : ℕ) (w : Paths q) :
    half ≤ discount I K n w := by
  have e : 1 - half = half := by
    unfold half
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  exact e.ge.trans (tsub_le_tsub_left (mul_le_one' le_rfl (rest_le I K n w)) _)

/-- A single paid adverse choice makes the whole trial pay one. -/
theorem discount_full {n : ℕ} {w : Paths q} {i : ι} (hi : i ∈ I)
    (e : 1 ≤ K i n w) : discount I K n w = 1 := by
  have z : rest I K n w = 0 :=
    Finset.prod_eq_zero hi (tsub_eq_zero_of_le e)
  simp [discount,z]

/-- Discounting uses no draw beyond the pathwise union of its observation supports. -/
theorem discount_alloc (u : ∀ i ∈ I, allocated (K i) (U i)) :
    allocated (discount I K) (used I U) := by
  intro n w a b h
  exact congrArg (fun z : ℝ≥0∞ => 1-half*z) (rest_alloc u n w a b h)

/-- The discounted union is a local reserve, not merely a marginal probability bound.
The noise may coordinate the coins, so each must come from one fresh letter. -/
theorem discount_budget (a : ∀ i ∈ I, Toss P V (U i) ticket coin (K i))
    (s : ∀ w, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (U i w) (U j w)) (four : I.card ≤ 4) :
    Budget P V (charge I.card) (discount I K) :=
  Seven.stake_budget a s (fun k l => Seven.four_test k (l.trans four)) half_le

end
end Gacs.Paper.Lift21
