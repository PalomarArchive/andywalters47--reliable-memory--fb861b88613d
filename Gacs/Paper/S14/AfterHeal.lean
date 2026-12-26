module

public import Gacs.Paper.S14.Healed

/-! The single-update case of Lemma 14.18(b).
Separate the actual equal-age input from the
earlier read used to produce the animation. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level}

/-- In the animation read the center is latent.
Its Watch-depth therefore reports one in both
directions, independent of the old counters. -/
theorem latent_probe (u : Input (Actor s)) (h : u.center.kind = .latent) (j : Bool) :
    (probe u j).val = 1 := by
  have n : ¬interior u j := fun k => k.1.2.1.2 h
  simp [probe,watch,n,count,healSpan,delta]

/-- A freshly animated child with those
observations cannot yet change its age through
Heal-sync. A fresh March counter has not fired. -/
theorem child_clocks (u : Input (Actor s)) (h : u.center.kind = .latent)
    (v : Input (Cell s)) :
    healSync v (probe u) = v.center ∧
    (march v (loaded p₁)).1 = v.center := by
  have k : ∀ j, ¬syncRequest v (probe u) j := by
    intro j a
    have b := a.2.2.1
    rw [latent_probe u h] at b
    omega
  exact ⟨by simp [healSync,syncAge,k],three_marches s v 0 (by decide)⟩

/-- A nonzero mark pointing toward an equal-age
child blocks March, while both directional
Heal-sync branches are also disabled. -/
theorem donor_clocks (u : Input (Cell s)) (j : Bool) (d : Bool → Depth)
    (w : Counter p₁) (m : points u.center.frozen j)
    (a : (u.side j).age = u.center.age) :
    healSync u d = u.center ∧ (march u w).1 = u.center := by
  have b : ∀ k, ¬syncRequest u d k := by
    intro k h
    have e := h.1
    have f : k = j := by cases k <;> cases j <;> simp [points] at m e ⊢ <;> omega
    subst k
    exact h.2.2.2.1 ((offset_zero _ _).mpr a.symm)
  refine ⟨by simp [healSync,syncAge,b],Thirteen.stationary _ _ (Or.inl ?_)⟩
  cases j <;> simp [points] at m <;> omega

/-- For the first common read of the realized
child and the same donor, a mark pointing at the
child and the child's fresh depth and timer suffice
to preserve this sibling pair under both clocks.
No lag or other field changes are hidden here. -/
theorem first_together (u : Input (Repair s)) (j : Bool) (w : Counter p₁)
    (v : valid (u.side j).toCell) (h : healAction u j w = .animate) :
    ∃ child : Cell s, valid child ∧ parent (repairActors u) child (healsFrom u w) j ∧
      ∀ (a b : Input (Cell s)), a.center = child → b.center = (u.side j).toCell →
        b.side (!j) = a.center → points b.center.frozen (!j) →
        ∀ d q, siblings (healSync a (probe (repairActors u))) (healSync b d) j ∧
          siblings (march a (loaded p₁)).1 (march b q).1 j := by
  obtain ⟨i,g,p,_,k,e,_,_⟩ := heal_parent u j w v h
  refine ⟨_,g,p,?_⟩
  intro a b ca cb l m d q
  have z : (b.side (!j)).age = b.center.age := by rw [l,ca,cb]; exact e
  have y := donor_clocks b (!j) d q m z
  have x := child_clocks (repairActors u) ((heal_animates _ _ _).mp h).1 a
  rw [x.1,x.2,y.1,y.2,ca,cb]
  exact ⟨k,k⟩

end
end Gacs.Paper.Fourteen
