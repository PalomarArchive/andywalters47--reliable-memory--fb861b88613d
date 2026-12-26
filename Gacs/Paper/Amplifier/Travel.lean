module

public import Gacs.Paper.Amplifier.Persist

/-! Consumer E, Lemma 21.4 for variant
1. Each measured read costs at least a quarter lower dwell.
Charge one source for that read and one possible arm birth.
The step may land just before the requested date. The blue
condition already covers that part of the previous window. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (u : Image b) (w : Sample b) (n : ℕ)

def readSlice (f : Layout) (n : ℕ) : Time := upper f.R n / 6

def move := ∀ x a v r, a ≤ r → r ≤ v → v ≤ r+readSlice b.plan n →
  (n = 0 ∨ (upper b.plan.R n:Time) ≤ a) →
  safe w n x a v (9*B b.plan.R n) →
  (∀ t, a ≤ t → t ≤ v → control u w n x t) →
  ∀ d, see u n w x v = some d →
    ∃ y z h, |y-x| ≤ 2*(B b.plan.R n:ℤ) ∧ recent b.plan n r z ∧
      see u n w y z = some h ∧ h.color = d.color

def spaceLeft (f : Layout) (n : ℕ) (x y : ℤ) (j : ℕ) :=
  |y-x| + (2*(j:ℤ)+7)*B f.R n

variable (o : Orbit b) {x : ℤ} {a t : Time} {R : ℤ} {s : Strong.Word 1}

def originColor (s : Strong.Word 1) (x : ℤ) (a : Time) (R : ℤ) :=
  ∀ y, |y-x| ≤ R → blue u w s n a y

/-- An occupied cell in the cone reads
the original color. The induction preserves
both the seven-body remaining margin and
the time to the original snapshot. -/
theorem rewind (h : markedHistory o n w) (p : replenish (shown o) w n)
    (m : move (shown o) w n) (k : safe w n x a t R)
    (g : originColor (shown o) w n s x a R)
    (past : n = 0 ∨ (upper b.plan.R n:Time) ≤ a)
    (j : ℕ) {y : ℤ} {v : Time} {d : Paint}
    (room : spaceLeft b.plan n x y j ≤ R)
    (l : a ≤ v) (z : v ≤ t) (remaining : v ≤ a+j*readSlice b.plan n)
    (read : see (shown o) n w y v = some d) : d.color = s := by
  have b₀ := (scales_pos b.plan.large n)
  induction j generalizing y v d with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at remaining
    have eq := le_antisymm remaining l
    subst v
    simp only [spaceLeft,Nat.cast_zero,mul_zero,zero_add] at room
    exact (g y (by omega)).2.2 y a d
      (by simp [across,b₀.1]) ⟨le_rfl,lt_add_of_pos_right _ (by have := b₀.2.2; positivity)⟩ read
  | succ j ih =>
    let r := min v (a+j*readSlice b.plan n)
    have l₀ : a ≤ r := le_min l le_self_add
    have l₁ : r ≤ v := min_le_left _ _
    have l₂ : v ≤ r+readSlice b.plan n := by
      unfold r
      rw [← min_add_add_right]
      exact le_min le_self_add (by simpa [Nat.cast_succ,add_mul,add_assoc] using remaining)
    simp only [spaceLeft,Nat.cast_succ,mul_add,mul_one,add_mul] at room
    have k₀ : |y-x| + 9*(B b.plan.R n:ℤ) ≤ R := by
      have a₀ : 0 ≤ 2*(j:ℤ)*B b.plan.R n := by positivity
      omega
    have tile : control (shown o) w n y a := controlled _ _ _ _ (g y (by omega))
    have a₁ : ∀ t', a ≤ t' → t' ≤ v → control (shown o) w n y t' :=
      fun _ u₀ u₁ => persistent w n o h p u₀ (local_safe w n k k₀ (u₁.trans z)) tile
    obtain ⟨y',u',h',v₀,⟨ur,near⟩,v₁,v₂⟩ :=
      m y a v r l₀ l₁ l₂ past (local_safe w n k k₀ z) a₁ d read
    have left : spaceLeft b.plan n x y' j ≤ R := by
      simp only [spaceLeft,add_mul]
      have := abs_sub_le y' y x
      omega
    apply v₂.symm.trans
    rcases le_total u' a with old | current
    · have inside : |y'-x| ≤ R := le_trans (le_add_of_nonneg_right
        (show (0:ℤ) ≤ (2*(j:ℤ)+7)*B b.plan.R n by positivity)) left
      exact (g y' inside).2.2 y' u' h' (by simp [across,b₀.1]) ⟨old,l₀.trans_lt near⟩ v₁
    exact ih left current (ur.trans (l₁.trans z)) (ur.trans (min_le_right _ _)) v₁

end
end Gacs.Paper.SelfOrg
