module

public import Gacs.Paper.Gap15.ClockFinishGrid

/-! G · §16.4 → §20.2. With any switching schedule, the pitch that changes bands on one integer step makes the true last-age to zero write of the controller. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


namespace FinishSpan
variable {j : Stage p e} (fs : j.FinishSpan o a b k)

def youngAt (j : Stage p e) (o : ℤ) (t : Time) (i : ℕ) :=
  newClock j.s (stateRow j.r j.h o t i).age

theorem young_grid (d : ⌊u⌋₊ = ⌊v⌋₊) :
    youngAt j o u n ↔ youngAt j o v n := by
  unfold youngAt stateRow
  rw [j.gridline _ u,j.gridline _ v,d]

include fs

theorem start_old (on : n < j.s.Q) : ¬youngAt j o b n := by
  have l := fs.old on
  have w := split_room _ fs.room
  have := (stages j.s).1
  unfold youngAt newClock newRange at *
  omega

theorem end_young (lim : b+(splitSpan j.s:Time)*j.s.high < v)
    (vb : v ≤ splitEnd j.s b) (l : n < j.s.Q) : youngAt j o v n :=
  fs.prefixRow.end_low fs.endAt fs.high fs.intact lim vb l

theorem cut (on : n < j.s.Q) (lo : b ≤ u) (d : adjacentDates u v)
    (hi : v ≤ splitEnd j.s b) (old : ¬youngAt j o u n) (new : youngAt j o v n) :
    (stateRow j.r j.h o u n).age.val = j.s.U-1 ∧
    (stateRow j.r j.h o v n).age.val = 0 := by
  let x := Nineteen.place j.s o n
  have jump : j.h x v ≠ j.h x u := by
    intro eq
    apply old
    unfold youngAt stateRow at *
    rw [← show j.h (Nineteen.place j.s o n) v = _ from eq]
    exact new
  have sw := d.changed (j:=j) jump
  have late := lo.trans_lt d.1
  have start : EarlyStrip.margin j (nearEnd j.s a) < v := fs.endAt.le.trans_lt late
  have now := fs.stays v ⟨late.le,hi⟩
  have body := j.cohort_resident now on
  obtain ⟨t,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt late) sw
  obtain ⟨live,_,_⟩ := j.late_prior fs.intact.dry (EarlyStrip.deep start) hi body next
  obtain ⟨_,g⟩ := j.clear_view fs.intact.dry _ _ (EarlyStrip.deep start) hi body v le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  obtain ⟨z,tz,zv,_,_,hit⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp next live g
  have zv' : z < v := (lt_add_of_pos_right _ (by
    have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le zv
  have oldLetter : j.h x z = j.h x u := by
    rcases le_total u z with h|h
    · exact d.held h zv' x
    exact (throughout j.ground.regular.right next tz.le zv').trans
      (throughout j.ground.regular.right next (tz.le.trans h) d.1).symm
  have prev := (fs.stays _ ⟨lo,d.1.le.trans hi⟩).2 n on
  apply must_cross (fs.edge on lo (d.1.le.trans hi)) old new _ (split_room _ fs.room)
  have before : (j.data x z).kind = .member := by
    change (j.A.F (j.h x z)).kind = .member
    rw [oldLetter]
    exact prev.2
  have move := j.unit_on (j.physical _ _ _ hit) before (now.2 n on).2
  change |offset (j.A.F (j.h x z)).age (j.A.F (j.h x v)).age| ≤ 1 at move
  rw [oldLetter] at move
  exact move

end FinishSpan


end Stage

end
end Gacs.Paper.Frontier
