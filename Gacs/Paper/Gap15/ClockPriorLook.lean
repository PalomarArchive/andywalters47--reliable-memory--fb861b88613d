module

public import Gacs.Paper.Gap15.ClockPriorCall

/-! G · §16.4 → §20.2. An observation between old-side switches is covered by the most recent timer. At least one remaining call pays its age and location up to that observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage.Intact
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k d : ℕ}
  (r : j.Intact o a b)


def initial (j : Stage p e) (o : ℤ) (a b t : Time) :=
  ∀ x v, a ≤ v → v ≤ EarlyStrip.margin j a → v ≤ b →
    j.priorCell o a ⟨x,v⟩ → splitBalance j.r j.h t ⟨x,v⟩ (j.calls x v)

include r
theorem consult (base : initial j o a b t)
    (lo : a ≤ v) (hi : v ≤ b) (now : j.priorCell o a ⟨x,v⟩)
    (seen : ∀ w, a ≤ w → w ≤ v → switch j.h x w →
      j.priorCell o a ⟨x,w⟩ → splitBalance j.r j.h t ⟨x,w⟩ (j.calls x w)) :
    splitBalance j.r j.h t ⟨x,v⟩ 0 := by
  by_cases h : v ≤ EarlyStrip.margin j a
  · exact (base x v lo h hi now).at_read le_self_add (march_range _).1 rfl rfl
  have early := EarlyStrip.deep (lt_of_not_ge h)
  have g : a+2*j.s.high < v := lt_of_not_ge early
  rw [two_mul,← add_assoc] at g
  obtain ⟨_,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.clear_view r.dry _ _ early hi now.1) now.1.1 (le_add_self.trans g.le)
  obtain ⟨s,sv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have near : v < s+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have paid := seen s (le_self_add.trans (le_of_add_le_add_right (g.le.trans near.le))) sv sw
  obtain ⟨same,_,level,rad⟩ := j.data_eq eq 0
  have before : j.priorCell o a ⟨x,s⟩ := by
    refine ⟨?_,?_,now.2.2.prev sv level⟩
    · simpa only [resident,same] using now.1
    rw [← same]
    exact now.2.1
  exact (paid before).at_read near.le (march_range _).1 level.symm rad.symm


end Stage.Intact
end
end Gacs.Paper.Frontier
