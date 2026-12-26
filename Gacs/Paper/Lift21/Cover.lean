module

public import Gacs.Paper.Lift21.Lift
public import Gacs.Paper.Lift21.Growth

/-! C ← 21.12 and 21.14. Pay for a complete family of overlapping two-body targets with the published guard on both sides. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Image b)
    (f : Layout) (n : ℕ) (a : ℤ)

def guard := 2 * (3*C₂/2)
def left (x : ℤ) := x - guard*(B f.R (n+1):ℤ)
def right (x : ℤ) := x + (guard+2:ℤ)*B f.R (n+1)
def targets := Finset.range (C₁-1)
def anchor (i : ℕ) := a + (i:ℤ)*B f.R (n+1)
def controlled (w : Sample b) (x : ℤ) :=
  ∀ y, x ≤ y → y + (B b.plan.R (n+1):ℤ) ≤ x + 2*(B b.plan.R (n+1):ℤ) →
    germBlue u w m.msg (n+1) (start b.plan (n+1)) y

/-- With the enlarged separation in 21.13, even the first and
last two-body targets have the entire printed 21.12 margin on
both sides, after reserving the lower restoration margin. -/
theorem interior (hf : Ready f) {i : ℕ} (h : i ∈ targets) :
    roomL f n a ≤ left f n (anchor f n a i) ∧
    right f n (anchor f n a i) ≤ roomR f n a := by
  have p : 0 < (B f.R (n+1):ℤ) := by exact_mod_cast (scales_pos f.large (n+1)).1
  have s : span f n < B f.R (n+1) := by linarith [thin f n hf]
  have l : 0 ≤ (i:ℤ) * B f.R (n+1) := by positivity
  have r : (i:ℤ)*B f.R (n+1) ≤ (C₁-2:ℤ)*B f.R (n+1) := by
    apply mul_le_mul_of_nonneg_right _ p.le
    have t := Finset.mem_range.mp h
    norm_num [C₁,C₂,Twelve.span₀] at t ⊢
    omega
  unfold roomL roomR left right anchor
  unfold span at *
  norm_num [C₁,C₂,Twelve.span₀,guard] at s r ⊢
  constructor <;> omega

/-- The two-body targets cover every translate of a full body
inside the upper strip, including all unaligned positions and
the last possible start. -/
theorem cover {w : Sample b}
    (h : ∀ i ∈ targets, controlled m u n w (anchor b.plan n a i)) :
    whole u w m.msg (n+1) (start b.plan (n+1)) a := by
  intro y l r
  let v := B b.plan.R (n+1)
  have p : 0 < v := (scales_pos b.plan.large (n+1)).1
  by_cases t : y < a + (↑(C₁-1:ℕ):ℤ)*v
  · obtain ⟨i,g,k,d⟩ := locate p l t
    exact h i (Finset.mem_range.mpr g) y k (by
      change y+(v:ℤ) ≤ a+i*(v:ℤ)+2*(v:ℤ)
      omega)
  · apply h (C₁-2) (Finset.mem_range.mpr (by decide)) y
    · change a+(↑(C₁-2:ℕ):ℤ)*v ≤ y
      norm_num [C₁,C₂,Twelve.span₀] at t ⊢
      omega
    · unfold anchor
      norm_num [C₁,C₂,Twelve.span₀] at r ⊢
      omega

/-- An extra unit in the rate absorbs every translated trial
price, even at the first level. No independence across translates. -/
theorem translates (c : ℝ) :
    (targets.card:ℝ) * portion f n c ≤ θ c f n := by
  have e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have z : (targets.card:ℝ) ≤ (2:ℝ)^16 := by
    norm_num [targets,C₁,C₂,Twelve.span₀]
  have p := z.trans (pow_le_pow_left₀ (by norm_num) e 16)
  unfold portion θ Adaptive.theta
  refine (mul_le_mul_of_nonneg_right p (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  nlinarith [(Nat.cast_nonneg (α := ℝ) n)]

end
end Gacs.Paper.Lift21
