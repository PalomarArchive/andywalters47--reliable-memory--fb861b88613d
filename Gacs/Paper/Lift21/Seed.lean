module

public import Gacs.Paper.Lift21.Guard

/-! D → C. Supply the real input to the first attempt of 21.11 from the one-hole hypothesis of 21.12. Occupancy at an earlier time alone is insufficient. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)
    {w : Sample b}

/-- An actual non-colony letter of the given color in K at
the incoming date. This does not assume it has grown yet. -/
def seed (w : Sample b) (z : ℤ) :=
  x ≤ z ∧ z + (B b.plan.R n:ℤ) ≤ x+2*(B b.plan.R (n+1):ℤ) ∧
  see (shown u) n w z (start b.plan n) = some ⟨m.msg,false⟩

/-- A short hole cannot straddle two candidate neighborhoods
one upper width apart. The chosen neighborhood lies in K. -/
theorem initial_run (e : LocalInput m u n x w) :
    ∃ y : ℤ, ∀ z, |z-y| < 3*(B b.plan.R n:ℤ) →
      x ≤ z ∧ z+(B b.plan.R n:ℤ) ≤ x+2*(B b.plan.R (n+1):ℤ) ∧
      germBlue (shown u) w m.msg n (start b.plan n) z := by
  obtain ⟨lo,hi,_,_,size,d⟩ := e.initial
  have p : 0 < (B b.plan.R n:ℤ) := by exact_mod_cast (scales_pos b.plan.large n).1
  have l : 23 * (B b.plan.R n:ℤ) ≤ B b.plan.R (n+1) := by
    rw [show B b.plan.R (n+1) = B b.plan.R n * Q b.plan.R n from rfl,mul_comm (B b.plan.R n)]
    exact_mod_cast Nat.mul_le_mul_right (B b.plan.R n)
      (b.plan.large.trans (base_factors b.plan.large n).1)
  have run (a : ℤ) (left : x ≤ a) (right : a ≤ x + B b.plan.R (n+1))
      (out : a+8*(B b.plan.R n:ℤ) ≤ lo ∨ hi ≤ a) :
      ∀ z, |z-(a+4*(B b.plan.R n:ℤ))| < 3*(B b.plan.R n:ℤ) →
      x ≤ z ∧ z+(B b.plan.R n:ℤ) ≤ x+2*(B b.plan.R (n+1):ℤ) ∧
      germBlue (shown u) w m.msg n (start b.plan n) z := by
    intro z hz
    rw [abs_lt] at hz
    refine ⟨by omega,by omega,d z ?_ ?_ (by omega)⟩
    · unfold Lift21.left
      exact le_trans (sub_le_self _ (by positivity)) (by omega)
    · unfold Lift21.right
      have g : 0 ≤ (guard:ℤ)*(B b.plan.R (n+1):ℤ) := by positivity
      rw [add_mul]
      omega
  by_cases k : x+8*(B b.plan.R n:ℤ) ≤ lo
  · exact ⟨_,run x le_rfl (by omega) (Or.inl k)⟩
  · exact ⟨_,run (x + B b.plan.R (n+1)) (by omega) le_rfl (Or.inr (by omega))⟩

/-- The lower blue premise provides a present letter. Applying
the other nearby blue tests at the letter's own anchor gives both
its germ-level flag and its color at the incoming date. -/
theorem seeded (e : LocalInput m u n x w) : ∃ z, seed m u n x w z := by
  obtain ⟨y,d⟩ := initial_run m u n x e
  have p : (0:ℤ) < B b.plan.R n := by exact_mod_cast (scales_pos b.plan.large n).1
  obtain ⟨z,v,l,g⟩ := (d y (by simp; omega)).2.2.1.1
  obtain ⟨l',r,k,t⟩ := d z l
  have a : across b.plan n z z := by simpa [across] using p
  have h : recent b.plan n (start b.plan n) (start b.plan n) := by
    have pos := (scales_pos b.plan.large n).2.2
    exact ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩
  have id : v = ⟨m.msg,false⟩ := by
    have i := k.2.2 _ _ _ a h g
    have j := t _ _ a g
    cases v
    exact congrArg₂ Paint.mk i j
  exact ⟨z,l',r,g.trans (congrArg some id)⟩

end
end Gacs.Paper.Lift21
