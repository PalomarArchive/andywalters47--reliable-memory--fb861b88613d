module

public import Gacs.Paper.S10.Recenter

/-! §10.16(b) → §20.2. Recover every prior short-dwell prohibition
from its centered tests when clearance includes the translated
windows. No enlargement is used to price the tests themselves. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {S D : Type} (L : Alphabet S D) (B : ℕ) (P : Period)
    (h : History ℤ S) (x : ℤ) (a : Time)

/-- Both switches in the old five-period test. -/
def priorShort :=
  ∃ u v, active P.upper a u ∧ active P.upper a v ∧ L.present (h x u) ∧
    switch h x u ∧ Seven.nextSwitch h x u v ∧ v < u+P.lower

/-- The previous unfinished-period test at any two active dates. -/
def priorLong :=
  ∃ u v, active P.upper a u ∧ active P.upper a v ∧ L.present (h x u) ∧
    u+P.upper ≤ v ∧ ¬∃ t, u < t ∧ t ≤ v ∧ switch h x t

/-- Allow recentering on every body from the prior test. -/
def dwellClear :=
  ∀ t, a < t+4*P.upper → t ≤ a+6*P.upper →
    ∀ y, body y B ⊆ I B x false → ¬affects L B h y t true

/-- A centered test always includes the center itself. -/
theorem self_body : body x B ⊆ I B x false := by
  rintro y ⟨k,r⟩
  rw [in_I]
  simp only [Bool.false_eq_true,ite_false]
  omega

/-- Recover the prior short test using the special dates at
an admissible center and the ongoing test at the beginning of the wait. -/
theorem prior_periods {y : ℤ} (g : dwellClear L B P h x a)
    (safe : ∀ w z, clear L B P.upper h w z false → ¬short L P h w z)
    (slow : ∀ w z, clear L B P.upper h w z true →
      ∀ y', |y'-w| ≤ (B:ℤ) → ¬long L P h y' z)
    (inside : body y B ⊆ I B x false) :
    ¬(priorShort L P h y a ∨ priorLong L P h y a) := by
  rintro (⟨u,v,i,_,m,b,k,small⟩|wait)
  · obtain ⟨z,zu,age,_,d⟩ := recenter i.1 m b k small
    have test : clear L B P.upper h y z false := by
      rintro t ⟨l,r⟩
      rintro ⟨p,q,bad⟩
      apply g t _ _ y inside ⟨p,smaller _ _ q,bad⟩
      · rw [show t+4*P.upper=t+2*P.upper+2*P.upper by ring]
        exact age.trans_lt (add_lt_add_left l _)
      · rw [show a+6*P.upper=a+3*P.upper+3*P.upper by ring]
        exact r.trans (add_le_add_left (zu.trans i.2) _)
    exact safe y z test ⟨u,v,d,small⟩
  obtain ⟨u,v,i,m,on,span,idle⟩ := wait
  have pos := P.pos.trans_le P.ordered
  have wide : clear L B P.upper h y u true := by
    rintro t ⟨l,r⟩
    apply g t _ _ y inside
    · rw [show t+4*P.upper=t+2*P.upper+2*P.upper by ring]
      exact i.1.trans (add_lt_add_left l _)
    · rw [show a+6*P.upper=a+3*P.upper+3*P.upper by ring]
      exact r.trans (add_le_add_left i.2 _)
  have cut : u < u+2*P.upper := lt_add_of_pos_right _ (by positivity)
  have z : u+P.upper ≤ u+3*P.upper :=
    add_le_add_right (by simpa using (mul_le_mul_of_nonneg_right
      (show (1:Time) ≤ 3 by norm_num) (zero_le : 0 ≤ P.upper))) _
  exact slow y u wide y (by simp)
    ⟨u,u+P.upper,le_rfl,⟨cut,le_self_add⟩,
      ⟨cut.trans_le (add_le_add_left le_self_add _),z⟩,on,le_rfl,
      fun ⟨t,l,r,h⟩ => idle ⟨t,l,r.trans span,h⟩⟩

end
end Gacs.Paper.Ten
