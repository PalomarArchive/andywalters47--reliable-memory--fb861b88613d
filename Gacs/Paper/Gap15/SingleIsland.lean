module

public import Gacs.Paper.Gap15.TwoCollars

/-! G → F. Eliminate staggered §19.5 candidates when the watched core meets one lower island. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- The only extra condition is a startup interval. The island may
overlap either body, either stamp, or the unobserved time gap. -/
theorem wet_impossible (f : Gap15.funded j.s) (e : Overlap j.r j.h)
    (one : OneIsland e) (old : 300000000002*j.s.high ≤ e.old) : False := by
  have late : 4*j.s.high ≤ e.old :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 300000000002) zero_le).trans old
  obtain ⟨i,ix,k,ky,dir,near,l,r⟩ := sides e (j.outer_overlap f e one late)
  obtain ⟨a,c,ready,room,first,span,clean⟩ := one.dates old
  have left := one.band ready room first (e.order.le.trans span) ix e.earlierRow.2.2 l
    (fun _ _ w q h => .inl ⟨w,q,h⟩) clean
  have right := one.band ready room (first.trans e.order.le) span ky e.otherRow.2.2 r
    (fun _ _ w q h => .inr ⟨w,q,h⟩) clean
  exact j.conflict f left right e.apart near

theorem wet (f : Gap15.funded j.s) (e : Overlap j.r j.h)
    (core : e.directCore x a)
    (hit : ¬Ten.clear j.L.L j.s.next.B j.s.next.high j.h x a false)
    (old : 300000000002*j.s.high ≤ e.old) : False :=
  j.wet_impossible f e (e.one_island f core hit) old

end Stage

end
end Gacs.Paper.Frontier
