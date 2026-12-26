module

public import Gacs.Paper.S14.Dwell

/-! Extract actual as well as legal observations at
the support provided by the separate tests. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)

variable {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x : ℤ} {u v : Time}

variable (p : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (b : switch h x u) (s : Seven.nextSwitch h x u v)
    (e : M.L.present (h x u))

include p r f b s e

/-- For the particular two switches, one anchor
works for both legal and actual computations. The
interval for choosing it can be arbitrarily small. -/
theorem anchor (g : armGuard M h x v) :
    ∃ a, a ≤ u ∧ Ten.dates12 M.L M.P h x a u v := by
  have d := upper p s e g r
  have pos := M.P.pos.trans_le M.P.ordered
  by_cases z : u = 0
  · subst u
    exact ⟨0,le_rfl,by simp [e],e,s,d.trans (by
      rw [two_mul]; exact add_le_add_right le_self_add _)⟩
  have up := lt_of_le_of_ne zero_le (Ne.symm z)
  obtain ⟨w,_,m,k⟩ := prior f up b
  obtain ⟨a,i,j⟩ := exists_between (max_lt m.1 (tsub_lt_self up pos))
  have wa := (le_max_left _ _).trans_lt i
  have ua := (le_max_right _ _).trans_lt i
  have az := (zero_le.trans_lt wa).ne'
  refine ⟨a,j.le,?_,e,s,?_⟩
  · rw [ite_eq_right (fun q => az q.1)]
    exact ⟨j,b,fun t l c => le_of_not_gt (fun q => (wa.trans l).not_ge (k t q c))⟩
  · rw [two_mul,← add_assoc]
    exact d.trans (add_le_add_left (tsub_le_iff_right.mp ua.le) _)

/-- A clean wide rectangle and its direct subrectangle force a legal update,
without specifying what its neighboring inputs were. -/
theorem permitted (g : armGuard M h x v) : Ten.validStep M.L M.Tr h x v := by
  obtain ⟨a,l,z⟩ := anchor p r f b s e g
  exact by_contradiction (fun q => p x a .legalComp (by simp)
    (arm_direct _ g a (l.trans s.1.le) z.2.2.2) ⟨u,v,z,q⟩)

/-- On the full neighborhood rectangles one obtains
a genuine read since the preceding switch, with lag
at least a quarter of the lower period and strictly
less than one upper period. -/
theorem observation (g : guard M h x v true) :
    ∃ t, u < t ∧ t+M.P.lower/4 ≤ v ∧ v < t+M.P.upper ∧
      h x t = h x u ∧
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h t) x) (h x v) := by
  obtain ⟨a,l,z⟩ := anchor p r f b s e (arm_self M g)
  have y : Ten.atomic M.L M.Tr M.B M.P h x u v := by
    exact by_contradiction (fun q => p x a .trans (by simp)
      (g a (l.trans s.1.le) z.2.2.2) (Or.inl ⟨u,v,z,q⟩))
  obtain ⟨t,k,m,c⟩ := y
  have q := upper p s e (arm_self M g) r
  refine ⟨t,k,m,q.trans_lt (add_lt_add_left k _),?_,c⟩
  by_contra d
  obtain ⟨w,i,j,o⟩ := change_between r k.le d
  have pos := M.P.pos
  have tv : t < v := (lt_add_of_pos_right _ (by positivity : 0 < M.P.lower/4)).trans_le m
  exact (j.trans_lt tv).not_ge (s.2.2 _ i o)

end
end Gacs.Paper.Fourteen
