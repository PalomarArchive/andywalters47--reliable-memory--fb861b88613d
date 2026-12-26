module

public import Gacs.Paper.S14.Tests
public import Gacs.Paper.S10.Recenter

/-! Local version of the tests used in §13. No
occupation before the previous switch is required. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)

variable {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x : ℤ} {u v : Time}

variable (p : passed M h) (b : switch h x u) (s : Seven.nextSwitch h x u v)
    (e : M.L.present (h x u))

include p s e

/-- If the preceding occupied period were too long,
a full upper interval just before the switch would
fail the wide test on the site or a neighbor. -/
theorem upper (g : armGuard M h x v) (r : rightConstant h) :
    v ≤ u+M.P.upper := by
  have pos := M.P.pos.trans_le M.P.ordered
  by_contra! z
  obtain ⟨a,k⟩ := exists_add_of_le (show M.P.upper ≤ v from le_add_self.trans z.le)
  rw [add_comm] at k
  have l : u < a := lt_of_add_lt_add_right (z.trans_eq k)
  have m : a-M.P.upper < a := tsub_lt_self (zero_le.trans_lt l) pos
  obtain ⟨d,t,n⟩ := exists_between (max_lt l m)
  have ud := (le_max_left _ _).trans_lt t
  have vd : d+M.P.upper < v := (add_lt_add_left n _).trans_eq k.symm
  have ad : a < d+M.P.upper := by
    have b := tsub_le_iff_right.mp (le_max_right u (a-M.P.upper))
    exact b.trans_lt (add_lt_add_left t _)
  have present : M.L.present (h x d) := by
    have c : h x d = h x u := by
      by_contra y
      obtain ⟨w,uw,dw,o⟩ := change_between r ud.le y
      exact (le_self_add.trans_lt vd).not_ge ((s.2.2 _ uw o).trans dw)
    rwa [c]
  have paid : v ≤ d+2*M.P.upper := by
    rw [k,two_mul,←add_assoc]
    exact add_le_add_left ad.le _
  obtain ⟨y,b,g⟩ := g
  apply p y d .trans (by simp) (g d (le_self_add.trans vd.le) paid)
  apply Ten.long_near _ _ _ _ _ _ _ b
  have hi : d+M.P.upper ≤ d+3*M.P.upper :=
    add_le_add_right (by simpa using (mul_le_mul_of_nonneg_right
      (show (1:Time) ≤ 3 by norm_num) (zero_le : 0 ≤ M.P.upper))) _
  have j : d < d+2*M.P.upper := lt_add_of_pos_right _ (by positivity)
  refine ⟨d,d+M.P.upper,le_rfl,⟨j,le_self_add⟩,
    ⟨j.trans_le (add_le_add_left le_self_add _),hi⟩,present,le_rfl,?_⟩
  rintro ⟨w,lw,rw',o⟩
  exact (rw'.trans_lt vd).not_ge (s.2.2 _ (ud.trans lw) o)

include b

/-- The direct support at v alone suffices to rule
out a preceding occupied dwell shorter than the minimum. -/
theorem lower (g : guard M h x v false) : u+M.P.lower ≤ v := by
  by_contra! d
  have pos := M.P.pos.trans_le M.P.ordered
  have seen : u < u+2*M.P.upper := lt_add_of_pos_right _ (by positivity)
  obtain ⟨a,l,_,_,pair⟩ := Ten.recenter seen e b s d
  apply p x a .dwell (by simp) (g _ (l.trans s.1.le) pair.2.2.2)
  exact Ten.short_central _ _ _ _ _ _ _ ⟨u,v,pair,d⟩

end
end Gacs.Paper.Fourteen
