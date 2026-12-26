module

public import Gacs.Paper.S17.Folds
public import Gacs.Paper.S15.Meter

/-! Lemmas 17.2 and 16.4 to §20. When a saturated link first
ceases blocking March, a pending write must not beat the Freeze
signal across the whole scar. Keep the printed p₁ countdown. After
a failed test the 66-dwell charge includes one outstanding read
and 65 remaining calls. Two opposing links still fit one p₁ cycle. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
open Fifteen (excess used)
variable {s : Level}

def linkPrice : ℕ := p₁/2
def pause : ℕ := p₁/2 - 1

/-- The latest failed observation and the outstanding response
fit the same two-direction price in the §16.4 rank. -/
theorem charge_read : pause + 1 = linkPrice ∧ 2 * linkPrice = p₁ := by decide

def halfway : Counter p₁ := ⟨pause,by decide⟩

def resumed (u : Input (Cell s)) (w : Counter p₁) :=
  if 0 < w.val ∧ w.val ≤ pause ∧ ¬mayMarch u then halfway else (march u w).2

def shoulderMarch (u : Input (Cell s)) (w : Counter p₁) :=
  ((march u w).1,resumed u w)

variable (u : Input (Cell s)) (w : Counter p₁)

/-- A failed check leaves at least 65 observations until the next
possible advance even for a previously pending attempt. -/
theorem bypass (h : ¬mayMarch u) :
    (shoulderMarch u w).1 = u.center ∧ pause ≤ (shoulderMarch u w).2.val := by
  have l : (march u w).1 = u.center := by simp [march,h]
  refine ⟨l,?_⟩
  simp only [shoulderMarch,resumed,h,not_false_eq_true,and_true,halfway]
  split
  · exact le_refl _
  rename_i k
  have a : pause = 65 := rfl
  have c : p₁ = 132 := rfl
  simp only [march,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq]
  split_ifs <;> simp only [loaded] <;> omega

/-- Each invocation consumes at most one unit of remaining time,
including disabled or corrupted phases. -/
theorem next_pause : w.val ≤ (resumed u w).val + 1 := by
  simp only [resumed,march,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,halfway,loaded]
  split_ifs <;> simp <;> omega

/-- An actual March write reloads the whole p₁ cycle. -/
theorem spaced (h : (march u w).1 ≠ u.center) : resumed u w = loaded p₁ := by
  have k := (Thirteen.moves _ _).mp h
  unfold resumed
  rw [ite_eq_right (fun e => e.2.2 k.2)]
  exact reload ((fires w).mpr k.1)

/-- The modified count incurs no excess on the 15.8 forward trace. -/
theorem no_cost :
    excess u.center.age (shoulderMarch u w).1.age w (shoulderMarch u w).2 = 0 := by
  by_cases h : 0 < w.val ∧ w.val ≤ pause ∧ ¬mayMarch u
  · have t := (bypass _ w h.2.2).1
    rw [t]
    change excess u.center.age u.center.age w (resumed u w) = 0
    rw [resumed,ite_eq_left h]
    have z : w.val ≠ 0 := h.1.ne'
    unfold excess
    rw [(offset_zero _ _).mpr rfl]
    norm_num [used,z,halfway,pause,p₁,p₀] at h ⊢
    omega
  simp only [shoulderMarch,resumed,ite_eq_right h]
  exact Fifteen.march_no_excess _ _

/-- Before a prescribed number of calls no age update is possible
on a column whose measured count is at least that number. -/
theorem not_yet (x : ℕ → Input (Cell s)) (c : ℕ → Counter p₁) (n : ℕ)
    (r : ∀ t, t < n → c (t+1) = resumed (x t) (c t))
    (e : n < (c 0).val) :
    ∀ t, t < n → (march (x t) (c t)).1 = (x t).center := by
  have l : ∀ t, t ≤ n → (c 0).val ≤ (c t).val + t := by
    intro t
    induction t with
    | zero => intro; omega
    | succ t ih =>
      intro g
      have z := ih (by omega)
      have d := next_pause (x t) (c t)
      rw [r t g]
      omega
  intro t p
  by_contra m
  have k := (Thirteen.moves _ _).mp m
  have b := l t p.le
  omega

end
end Gacs.Paper.Seventeen
