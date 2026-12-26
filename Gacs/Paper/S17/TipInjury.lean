module

public import Gacs.Paper.S17.TipCone

/-! §17.2. Any exceptional endpoint must be close to an actual direct injury. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- Require evidence of an actual lower hit reaching the end
cone. The date is arbitrary within the single charged watch. -/
def tipInjury (k : ℕ) :=
  ∃ z t, hitAt j.s j.L j.h e.y e.a false z t ∧
    |z-Nineteen.place j.s e.y k| ≤ 500000005*(j.s.B:ℤ)

/-- No lower tests in the clipped cone can fail at an
uninjured site. This includes the two prior warm dwells. -/
theorem safe_tip (absent : ¬e.tipInjury k)
    (start : e.u ≤ a+2*j.s.high) (stop : b ≤ e.v) :
    j.testedTip e.y k 500000000 a b := by
  intro l on w h
  refine e.pitch_test on.1 (start.trans (add_le_add_left h.1 _)) (h.2.trans stop) ?_
  intro z t hit near _ _
  refine absent ⟨z,t,hit,?_⟩
  obtain ⟨left,right⟩ := on.2
  have B : (0:ℤ) ≤ j.s.B := by positivity
  have low : (k:ℤ) ≤ (l:ℤ)+500000000 := by exact_mod_cast left
  have high : (l:ℤ) ≤ (k:ℤ)+500000000 := by exact_mod_cast right
  have q := mul_le_mul_of_nonneg_right low B
  have h := mul_le_mul_of_nonneg_right high B
  rw [add_mul] at q h
  unfold Nineteen.place at near ⊢
  rw [abs_le] at near ⊢
  omega

/-- Both ends cannot be exceptional in the same episode. -/
theorem tips_unique {l : ℕ} (c : Core j.s i)
    (one : outer j.s k) (two : outer j.s l)
    (bad : e.tipInjury k) (also : e.tipInjury l) : k = l := by
  obtain ⟨y,t,h,near⟩ := bad
  obtain ⟨z,v,g,other⟩ := also
  have short : |y-z| < 4*(j.s.next.B:ℤ) := by
    have l := Ten.in_I.mp h.1
    have r := Ten.in_I.mp g.1
    simp only [Bool.false_eq_true,ite_false] at l r
    rw [abs_lt]
    omega
  have close := (grouped j.r j.h e.guarded h g short).1
  change |y-z| < 12*(j.s.B:ℤ) at close
  have sz := c.size
  have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have far (k l : ℕ) (w : k+2000000000 ≤ l) :
      (k:ℤ)*j.s.B+2000000000*j.s.B ≤ (l:ℤ)*j.s.B := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w) B.le
  unfold Nineteen.place at near other
  unfold outer at one two
  rw [abs_le] at near other
  rw [abs_lt] at close
  by_contra ne
  rcases lt_or_gt_of_ne ne with q|q
  · have gap := far k l (by omega)
    omega
  have gap := far l k (by omega)
  omega

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
