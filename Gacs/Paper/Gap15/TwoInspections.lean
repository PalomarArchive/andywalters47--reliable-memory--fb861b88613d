module

public import Gacs.Paper.Gap15.QuietSlices

/-! G → F. On a common undamaged interval a single missing pitch forces two simultaneous conflicting memberships. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {o o' : ℤ} {dir dir' : Bool} {c : Time}

/-- There is no gap assumption here. A missing residue for
one side forces a missing residue for the other. Their two
cost estimates then apply on the same seven-billion slice. -/
theorem no_inspections (f : Gap15.funded j.s)
    (l : InspectionBand j.r j.h o i dir a c b)
    (r : InspectionBand j.r j.h o' k dir' a c t)
    (diff : o ≠ o')
    (near : |Nineteen.place j.s o i-Nineteen.place j.s o' k| < (j.s.B:ℤ))
    (prior : ¬atIndex j.r j.h o i (a+2*j.s.high)) : False := by
  have hp := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have old : a+j.s.high < a+2*j.s.high := by rw [two_mul]; exact add_lt_add_right (lt_add_of_pos_right _ hp) _
  let anchor := a+2*j.s.high+170000*j.s.high
  let common := a+5000000000*j.s.high
  have af : anchor+4000000000*j.s.high+170000*j.s.high ≤ common := by
    unfold anchor common
    rw [show a+2*j.s.high+170000*j.s.high+4000000000*j.s.high+170000*j.s.high =
      a+4000340002*j.s.high by ring]
    gcongr; norm_num
  have ac : anchor+4000000000*j.s.high ≤ common := le_self_add.trans af
  have left : anchor ≤ common := le_self_add.trans ac
  have rest : common+11000000000*j.s.high ≤ a+30000000000*j.s.high := by
    unfold common
    rw [show a+5000000000*j.s.high+11000000000*j.s.high = a+16000000000*j.s.high by ring]
    gcongr; norm_num
  have late := le_self_add.trans rest
  obtain ⟨w,wl,_,mw,sl⟩ := j.recover_at f l old (left.trans late) prior
  obtain ⟨v,vl,vh,m⟩ := Slices.earlier sl (j.slice_bound f) mw (le_refl anchor)
    (ac.trans (late.trans wl))
  have no : ¬atIndex j.r j.h o' k v :=
    clash j.ok.1.1 diff near (present_member (c:=j.c) (M:=j.M) rfl m j.ground l.addr)
  have wv := (add_le_add_left vh _).trans af
  obtain ⟨z,zl,_,mz,sr⟩ := j.recover_at f r
    ((old.trans_le le_self_add).trans vl) (wv.trans late) no
  have ls : Slices j.A o (Nineteen.place j.s o i) dir common w :=
    fun x => sl (left.trans x)
  have rs : Slices j.A o' (Nineteen.place j.s o' k) dir' common z :=
    fun x => sr (wv.trans x)
  rcases le_total w z with wz|zw
  · exact j.no_pair (j.slice_bound f) ls rs mw mz diff near wz (rest.trans wl)
  rw [abs_sub_comm] at near
  exact j.no_pair (j.slice_bound f) rs ls mz mw diff.symm near zw (rest.trans zl)

theorem conflict (f : Gap15.funded j.s)
    (l : InspectionBand j.r j.h o i dir a c b)
    (r : InspectionBand j.r j.h o' k dir' a c t)
    (diff : o ≠ o')
    (near : |Nineteen.place j.s o i-Nineteen.place j.s o' k| < (j.s.B:ℤ)) : False := by
  by_cases miss : atIndex j.r j.h o i (a+2*j.s.high)
  · exact j.no_inspections f r l diff.symm (by rwa [abs_sub_comm]) (clash j.ok.1.1 diff near miss)
  exact j.no_inspections f l r diff near miss

end Stage

end
end Gacs.Paper.Frontier
