module

public import Gacs.Paper.S14.Accounting

/-! The corrected local-unit comparison recorded
on #4110. In the two inequalities of p.137 alone,
express τ₂ in units of T•. All actual elapsed-time
bounds keep their physical dimensions. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (x : Sprout s) (r : Time)

def localCost := 5*r*((p₂:Time)+1)*(centerDist x.toCell).toNat

def pushWindow :=
  gGrowing x.toCell ∧ (x.age.val:Time) + s.plan.R*x.size.val/10 <
    (x.stageEnd.val:Time) + localCost x r

def yieldWindow :=
  gGrowing x.toCell ∧ (x.age.val:Time) + localCost x r < x.stageEnd.val

/-- Multiplying the local comparison cost by
one upper period recovers the exact printed term. -/
theorem in_periods : localCost x r * s.high = allowance x r := by
  unfold localCost allowance tau
  ring

/-- A middle part common to both growth tests
at all levels. Every cell at distance at most its
size incurs a local cost at most a tenth of R times
that size. R, the ratio and the residual age margin
are explicit. -/
theorem common_window (ratio : r ≤ 3/2)
    (room : 75*(p₂+1) ≤ s.plan.R)
    (d : centerDist x.toCell ≤ x.size.val) (g : gGrowing x.toCell)
    (m : 10*x.age.val + s.plan.R*x.size.val < 10*x.stageEnd.val) :
    pushWindow x r ∧ yieldWindow x r := by
  have e : ((centerDist x.toCell).toNat : Time) ≤ x.size.val := by
    exact_mod_cast (show (centerDist x.toCell).toNat ≤ x.size.val by omega)
  have z : 10*localCost x r ≤ s.plan.R*x.size.val :=
    calc
      _ = (50*r)*((p₂:Time)+1)*(centerDist x.toCell).toNat := by unfold localCost; ring
      _ ≤ (50*(3/2))*((p₂:Time)+1)*x.size.val :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio zero_le) zero_le)
          e zero_le zero_le
      _ = 75*((p₂:Time)+1)*x.size.val := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast room) zero_le
  have p : 10*(x.age.val:Time) + s.plan.R*x.size.val < 10*x.stageEnd.val := by
    exact_mod_cast m
  have t : (0:Time) < 10 := by norm_num
  have v : (x.age.val:Time) + s.plan.R*x.size.val/10 < x.stageEnd.val := by
    apply lt_of_mul_lt_mul_left _ t.le
    convert p using 1
    rw [mul_add,mul_div_cancel₀ _ t.ne']
  refine ⟨⟨g,v.trans_le le_self_add⟩,g,?_⟩
  apply lt_of_mul_lt_mul_left _ t.le
  rw [mul_add]
  exact (add_le_add_right z _).trans_lt p

/-- A family of parameter assignments with the
required local margin can still be chosen with
arbitrary larger separate lower bounds. -/
theorem room_layout (a K h q : ℕ) (w : 9 ≤ a) (p : 0 < K)
    (l : 1 ≤ h) (b : h ≤ a) :
    ∃ f : Eleven.Layout, f.a = a ∧ f.K = K ∧ f.h = h ∧
      75*(p₂+1) ≤ f.R ∧ q ≤ f.R := by
  obtain ⟨f,z,t,v,n⟩ := Eleven.choose_layout a K h (max (75*(p₂+1)) q) w p l b
  exact ⟨f,z,t,v,max_le_iff.mp n⟩

end
end Gacs.Paper.Fourteen
