module

public import Gacs.Paper.S17.CrossSection

/-! G → F. Limit unresolved movement under the direct guard to a narrow overlap or first four periods unless the full §16.1 wide tests hold. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Seventeen.Locus

/-- Four lower dwell units of age suffice for a two-dwell
opening margin before the earlier stamp. -/
theorem before_pair (long : 4*s.high ≤ v) (short : t < v+Nineteen.lookback s) :
    ∃ a : Time, 2*s.high ≤ a ∧ a+s.high < v ∧ t ≤ a+runTime s := by
  have pos := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  have enough : 2*s.high ≤ v := (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4)
    zero_le).trans long
  obtain ⟨a,r⟩ := exists_add_of_le enough
  rw [add_comm] at r
  refine ⟨a,?_,?_,short.le.trans ?_⟩
  · rw [r,show (4:Time) = 2+2 by norm_num,add_mul] at long
    exact le_of_add_le_add_right long
  · rw [r,two_mul]
    exact add_lt_add_right (lt_add_of_pos_right _ pos) _
  rw [r]
  unfold runTime Nineteen.lookback Level.high
  push_cast
  exact le_of_eq (by ring)

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- A conflicting earlier body cannot contain a deep later
address. This uses the actual issuing table, not a region-wide
membership assumption or idealized propagation. -/
theorem dry_edge (f : Gap15.funded j.s) (e : Overlap j.r j.h)
    (core : e.directCore x a)
    (dry : Ten.clear j.L.L j.s.next.B j.s.next.high j.h x a false)
    (long : 4*j.s.high ≤ e.old) :
    narrowOverlap j.s e.left e.other := by
  by_contra wide
  obtain ⟨i,l,g⟩ := interior_pitch e.apart wide
  have side := g (Nineteen.place j.s e.other i) (by rw [sub_self,abs_zero]; positivity)
  have clean := e.touched f core dry l side.1 side.2
  obtain ⟨z,beg,age,elapsed⟩ := before_pair long (e.before.trans_lt e.recent)
  obtain ⟨w,seen,no⟩ := j.escapes f l e.earlierRow.2.2 e.otherRow.2.2
    e.apart e.distance clean beg age e.order.le elapsed
  exact no (g w seen)

/-- Every guarded conflict gives the full wide attribution
windows, a pair too early for the observation law, or a thin
edge with a completely clean protected core. -/
theorem cases_guarded (f : Gap15.funded j.s) (e : Overlap j.r j.h) :
    (widePast j.s j.L j.h e.left e.old ∧ widePast j.s j.L j.h e.other e.later) ∨
    (∃ x a, e.directCore x a ∧ Ten.clear j.L.L j.s.next.B j.s.next.high j.h x a false ∧
      (e.old < 4*j.s.high ∨ narrowOverlap j.s e.left e.other)) := by
  rcases e.alternative f with test|⟨x,a,g,z⟩
  · exact Or.inl test
  exact Or.inr ⟨x,a,g,z,or_iff_not_imp_left.mpr (fun h => j.dry_edge f e g z (not_lt.mp h))⟩

end Stage

end
end Gacs.Paper.Frontier
