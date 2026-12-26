module

public import Gacs.Paper.S15.Variations

/-! Lemma 15.8(c), p.150. Account for
the actual p₁ countdown, including partial
timers and arbitrary initial phases. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

open Ten (Input)

def used (w : Counter p₁) := if w.val = 0 then 0 else p₁-w.val

def excess (x y : Age s) (w v : Counter p₁) : ℕ :=
  ((p₁:ℤ)*offset x y + used v - used w - 1).toNat

/-- A partial March timer has consumed
at most p₁−1 opportunities. -/
theorem used_lt (w : Counter p₁) : used w < p₁ := by
  have p : 0 < p₁ := by decide
  unfold used
  split <;> omega

/-- A single timer transition cannot have
consumed two new opportunities, including
a disabled call and a corrupted zero timer. -/
theorem next_used (w : Counter p₁) (a : Bool) :
    used (waitStep a w).2 ≤ used w+1 := by
  cases a
  · rw [cancel]
    simp [used,loaded]
  have l := w.isLt
  simp only [used,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,loaded]
  split_ifs <;> simp
  omega

/-- The actual 13.3 update pays all its
own age progress, whether or not the test
fires or succeeds. -/
theorem march_no_excess (u : Input (Cell s)) (w : Counter p₁) :
    excess u.center.age (march u w).1.age w (march u w).2 = 0 := by
  have e := one_march u w
  change p₁*(march u w).1.age.val + used (march u w).2 ≤
    p₁*u.center.age.val + used w + 1 at e
  unfold excess
  rw [(march_amount u w).1]
  norm_num [p₁,p₀] at e ⊢
  omega

/-- When a child starts with a fresh
counter, copying the age incurs no charge
regardless of the parent's timer phase. -/
theorem copied_fresh {x y : Age s} (w : Counter p₁) (h : x = y) :
    excess x y w (loaded p₁) = 0 := by
  unfold excess
  rw [(offset_zero _ _).mpr h]
  simp [used,loaded]
  omega

/-- If a different writer uses at most one
age step while the March counter is held or
clocked normally, only a positive correction
can add cost, and that cost is at most p₁. -/
theorem correction_cost {x y : Age s} {w v : Counter p₁}
    (h : |offset x y| ≤ 1) (f : v = w ∨ ∃ a, v = (waitStep a w).2) :
    excess x y w v ≤ if offset x y = 1 then p₁ else 0 := by
  have d : used v ≤ used w+1 := by
    rcases f with rfl|⟨a,rfl⟩
    · omega
    exact next_used _ _
  rw [abs_le] at h
  unfold excess
  split <;> norm_num [p₁,p₀] at h ⊢ <;> omega

end
end Gacs.Paper.Fifteen
