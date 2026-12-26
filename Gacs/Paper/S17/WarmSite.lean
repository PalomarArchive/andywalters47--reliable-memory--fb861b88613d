module

public import Gacs.Paper.S17.WarmGrant

/-! §17.2. The actual service and clock obligations needed for a warm completed domain. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- The short two-sided opening waits 179 further upper periods to
establish survival through the paid tip test. The long end-heal
case still uses its original observation dates. -/
def serviceTail (j : Stage p d) (r : Rims j.s) : Time :=
  if r.length ≤ 21 then 179*j.s.high else 0

def observeAt (j : Stage p d) (a : Time) (r : Rims j.s) :=
  settledAt j.A a r + (j.serviceTail r + 168*j.s.high)

def warmEnd (j : Stage p d) (a : Time) (r : Rims j.s) :=
  settledAt j.A a r + (j.serviceTail r + 170*j.s.high)

variable {r : Rims j.s}

theorem observe_end : j.observeAt a r + 2*j.s.high = j.warmEnd a r := by
  unfold observeAt warmEnd
  ring

theorem after_rounds :
    rounds j.A (purged j.A a) r.length ≤ settledAt j.A a r := le_self_add

theorem paid_observation : j.warmEnd a r ≤ a+100010*j.s.high := by
  by_cases quick : r.length ≤ 21
  · have size : (r.length : Time) ≤ 21 := by exact_mod_cast quick
    rw [warmEnd,serviceTail,ite_eq_left quick]
    change a+5700*j.s.high+(r.length:Time)*(2174*j.s.high)+2772*j.s.high+
      (179*j.s.high+170*j.s.high) ≤ _
    calc
      _ ≤ a+5700*j.s.high+21*(2174*j.s.high)+2772*j.s.high+
          (179*j.s.high+170*j.s.high) := by gcongr
      _ = a+54475*j.s.high := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have h := healing_budget j.A a r
  change settledAt j.A a r + 160*j.s.high ≤ a+100000*j.s.high at h
  calc
    _ = settledAt j.A a r + 160*j.s.high + 10*j.s.high := by rw [warmEnd,serviceTail,ite_eq_right quick];ring
    _ ≤ a + 100000*j.s.high + 10*j.s.high := add_le_add_left h _
    _ = _ := by ring

/-- A physical §17.2 episode. The surviving old pieces need a
joint with no interfering command or two dwells of contact.
Only the unique remaining seam can require the beam calculation.
The central and neighboring tests are supplied separately. -/
structure RepairSite (j : Stage p d) (x : ℤ) (a : Time) (r : Rims j.s) : Prop where
  empty : ∀ i, r.L ≤ i → i < r.R → ¬member j.A (Seventeen.baseAt j.A x i) (purged j.A a)
  front : Crossing j.A j.issuer j.portal x r (purged j.A a) (j.warmEnd a r)
  age : ∀ i, r.L ≤ i → i < r.R →
    Seventeen.young j.A (Seventeen.baseAt j.A x i) (purged j.A a) (j.warmEnd a r)
  old : ∀ i, i+1 < j.s.Q → i+1 < r.L ∨ r.R ≤ i →
    j.earlierBond x i (purged j.A a) (settledAt j.A a r) (j.warmEnd a r)
  meet : ∀ i, seamAt j.A x r (purged j.A a) (settledAt j.A a r) i →
    (∀ k, seamAt j.A x r (purged j.A a) (settledAt j.A a r) k → i = k) →
    0 < r.L → r.R < j.s.Q → i+1-r.L + (r.R-(i+1)) ≤ delta →
    j.earlierBond x i (purged j.A a) (settledAt j.A a r) (j.warmEnd a r) ∨
      warmConflict j.A x (settledAt j.A a r + j.serviceTail r) i

/-- Actual service grants and the age bound identify the
unique possible pair of independently advancing fronts. -/
theorem RepairSite.filled (q : j.RepairSite x a r) (f : funded j.s)
    (safe : j.watchedRow x (purged j.A a) (j.warmEnd a r)) :
    Filled j.A x r (purged j.A a) (settledAt j.A a r) := by
  have stop : settledAt j.A a r ≤ j.warmEnd a r := le_self_add
  refine ⟨j.ground,le_self_add.trans after_rounds,q.empty,
    fun i h => (q.front.placed j.fills j.writesFace (j.protocol f) after_rounds stop i h).1,
    ?_,?_,?_⟩
  · intro i _ h
    have checks := safe i (h.trans_le r.inside)
    exact ⟨checks.warm,fun y u w l b => checks.test y u w l (b.trans stop)⟩
  · exact fun i l h w p u => q.age i l h w p (u.trans stop)
  exact fun i h w l u => q.front.steady.aligned i h w l (u.trans stop)

end Stage

end
end Gacs.Paper.Frontier

