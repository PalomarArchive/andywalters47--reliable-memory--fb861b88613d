module

public import Gacs.Paper.S20.Lane

/-! Consumer F. The chosen request has
bounded support and is fixed by its
prefix on all physical paths. The guard
used to read its coin is proved only
when the lower work patch is fresh. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Seven (region filtration Selector)
open Lift21 (Schedule Request Slot)

variable {b : Bottom} {c : ℝ} (q : Scheme b) (m : Trial b c)
    (n : ℕ) (x : ℤ) (a : Time) (d : Anchor q m n x a)

def nameTime : Seven.Kind Request → Seven.Kind Time
  | .test r => .test r.2.2
  | .killer => .killer
  | .dummy => .dummy

def reduceReq (z : Seven.Condition Request) : Seven.Condition Time := (nameTime z.1,z.2)

def stopped : Selector (filtration (b.q+1)) (lane q m n x a d).interval Time :=
  let S := (lane q m n x a d).selector ticket
  { atDate := S.atDate
    choose := reduceReq ∘ S.choose
    stop := S.stop
    lies := S.lies
    finite := by rw [Set.range_comp]; exact S.finite.image _
    known := fun D => S.known (reduceReq ⁻¹' D)
    future := S.future }

/-- On every path, including a path
outside the premise on which the slot
will be used, the expenditure fits. -/
theorem fits (w : Sample b) :
    region (((stopped q m n x a d).choose w).2) ⊆
      region (future b.plan (n+1) x a) :=
  (lane q m n x a d).housed ticket w

/-- The stopped selector actually asks
for the recorded first-cell sample on
each relevant initial history. -/
theorem picked {w : Sample b} (e : w ∈ crop q m n x a) :
    (stopped q m n x a d).choose w = (.test (d.when w),future b.plan n x (d.when w)) := by
  let S := lane q m n x a d
  change reduceReq (Schedule.issueAt b.plan n (S.issued ticket w)) = _
  rw [S.preserved ticket e]
  change reduceReq (Schedule.issueAt b.plan n
    (if ticket = ticket then some (appeal x (d.when w)) else none)) = _
  rw [ite_eq_left rfl]
  rfl

/-- A lower hit in the required W₀
would already have hit the fixed work
patch. All dates are physical time. -/
theorem lower_clean {w : Sample b} (e : w ∈ crop q m n x a) :
    Ten.clear (layer (scheme q) n).L (B b.plan.R n) (upper b.plan.R n)
      (hist (scheme q) n w) x (d.when w) false := by
  rintro t a' ⟨y,l,g⟩
  have k : 23*B b.plan.R n ≤ B b.plan.R (n+1) := (Eleven.step b.plan.large n).bigW
  rw [Ten.in_I] at l
  simp only [Bool.false_eq_true,ite_false] at l
  apply e.2.2.1 y (by omega) (by omega) t
  · have b₀ := (d.delay w e).1
    have k₀ := a'.1
    rw [← NNReal.coe_le_coe] at b₀
    rw [← NNReal.coe_lt_coe] at k₀ ⊢
    push_cast at k₀ b₀ ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (upper b.plan.R n)]
  · exact a'.2.trans (add_le_add (d.delay w e).2
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  rw [← e.2.1.1.2,Ten.damage_iff]
  exact g

end
end Gacs.Paper.Twenty
