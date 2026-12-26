module

public import Gacs.Paper.Gap15.ClockRolling

/-! G · §16.4 → §20.2. Reduce a clock consultation to a committed record in the very same phase. Only clocks before the terminal age appear in the induction. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage.EarlyStrip
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k d : ℕ}
  (r : j.EarlyStrip o a b i)


/-- Pay for the initial collar once. The active countdown is included. -/
def first (j : Stage p e) (o : ℤ) (a b t : Time) (k d : ℕ) :=
  ∀ x v, a ≤ v → v ≤ margin j a → v ≤ b → j.beforeCut o x v → j.bank t k d x v

include r
theorem consult (base : first j o a b t k d)
    (lo : a ≤ v) (hi : v ≤ b) (now : j.beforeCut o x v)
    (seen : ∀ w, a ≤ w → w ≤ v → switch j.h x w →
      j.beforeCut o x w → j.bank t k d x w) :
    Timed j.r j.h t ⟨x,v⟩ k d := by
  by_cases h : v ≤ margin j a
  · exact Reserved.at_time (base x v lo h hi now) rfl rfl rfl le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)) (march_range _).1
  have early := deep (lt_of_not_ge h)
  have g : a+2*j.s.high < v := lt_of_not_ge early
  rw [two_mul,← add_assoc] at g
  obtain ⟨w,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.clear_view r.dry _ _ early hi now.1) now.1.1 (le_add_self.trans g.le)
  obtain ⟨s,sv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have near : v < s+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have paid := seen s (le_self_add.trans (le_of_add_le_add_right (g.le.trans near.le))) sv sw
  obtain ⟨same,_,age,rad⟩ := j.data_eq eq k
  exact Reserved.at_time (paid (by simpa only [beforeCut,resident,same] using now))
    rfl age rad sv near (march_range _).1

end Stage.EarlyStrip
end
end Gacs.Paper.Frontier
