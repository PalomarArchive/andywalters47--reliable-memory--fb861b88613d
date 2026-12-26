module

public import Gacs.Paper.S17.RimDate

/-! G → F. Resolve the dry branch of the guarded handover used in §§19–20 from the physical member history. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Seventeen.Locus
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- A pair of disputed member stamps late enough to pay for both local
healing histories contradicts a clean lower core on either side.
The first definitely missing pitch pays for the second by forcing a
conflicting member early. Both then require too much occupied time. -/
theorem dry_impossible (f : Gap15.funded j.s) (e : Overlap j.r j.h)
    (core : e.directCore x u)
    (dry : Ten.clear j.L.L j.s.next.B j.s.next.high j.h x u false)
    (late : 15000127924*j.s.high ≤ e.old) : False := by
  have long : 4*j.s.high ≤ e.old :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans late
  have w := j.dry_edge f e core dry long
  obtain ⟨i,li,k,lk,dir,near,ox,oy⟩ := sides e (dry_slender w)
  obtain ⟨a,warm,beg,span⟩ := short_calendar late (e.before.trans_lt e.recent)
  obtain ⟨dx,dy⟩ := e.deep f core dry li lk near
  have ex : Search j.s j.L j.h (Nineteen.place j.s e.left i) a e.old :=
    ⟨dx,warm,e.order.le.trans span⟩
  have ey : Search j.s j.L j.h (Nineteen.place j.s e.other k) a e.later := ⟨dy,warm,span⟩
  have le₀ : a ≤ e.old := by rw [beg]; exact le_self_add
  have left := j.at_stamp f li e.earlierRow.2.2 dx warm le₀ ex.span
  have right := j.at_stamp f lk e.otherRow.2.2 dy warm (le₀.trans e.order.le) ey.span
  have pay : sliceBound j.A := j.slice_bound f
  have interval := (no_dual_window j.s a).le.trans beg.ge
  by_cases hit : atIndex j.r j.h e.left i (startRim j.s a)
  · have miss := clash j.ok.1.1 e.apart near hit
    have back := near
    rw [abs_sub_comm] at back
    obtain ⟨ry,lx⟩ := j.rim_both f lk li oy.start ox.start e.apart.symm back ey ex
      (beg.ge.trans e.order.le) right miss
    exact j.no_pair pay lx ry left right e.apart near e.order.le interval
  obtain ⟨lx,ry⟩ := j.rim_both f li lk ox.start oy.start e.apart near ex ey beg.ge left hit
  exact j.no_pair pay lx ry left right e.apart near e.order.le interval
end Stage

end
end Gacs.Paper.Frontier
