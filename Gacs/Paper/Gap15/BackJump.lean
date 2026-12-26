module

public import Gacs.Paper.Gap15.OuterLoss

/-! G → §15.17, x3. A loss after sustained contact gives a backward jump to another actual exposed member, with the same orientation. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

open Seventeen.Locus Gap15
variable {o : ℤ}

/-- The real death event and its pending observation. There is a
nonzero backward charge, and no condition that the next position
was a settled member before that observation. -/
structure LostSide (x : ℤ) (r : Bool) (u b : Time) : Prop where
  step : switch j.A.h (Gap15.near j.A x r) b
  dead : ¬(j.occupant (Gap15.near j.A x r) b).kind.live
  call : PhysicalRead j.A (Gap15.near j.A x r) u b
  spent : u+j.A.M.P.lower/4 ≤ b
  bond : ∀ v ∈ Set.Ico u b, siblings (j.occupant x v)
    (j.occupant (Gap15.near j.A x r) v) r
  origin : (j.occupant (Gap15.near j.A x r) u).addr.val =
    (j.occupant x u).addr.val + sign r
  outward : freeFace j.A (Gap15.near j.A x r) r u

namespace FaceStart
variable {j : Stage p d}
variable (e : j.FaceStart x r a b t)
include e

/-- An old linked neighbor that is now missing had to see
an exposed edge toward the outside, never toward the cell that
is still there. This is the physical observation of the last
switch of the former neighbor. -/
theorem jump (fund : Gap15.funded j.s)
    (age : away (j.occupant x t) (splitYears+1))
    (date : a ≤ v) (full : v+2*j.A.M.P.upper ≤ b)
    (old : ∀ w ∈ Set.Ico v b, siblings (j.occupant x w)
      (j.occupant (Gap15.near j.A x r) w) r) :
    ∃ u, v < u ∧ j.LostSide x r u b := by
  have H := j.A.M.P.pos.trans_le j.A.M.P.ordered
  have lt : v < b := (lt_add_of_pos_right _ (by positivity : 0 < 2*j.A.M.P.upper)).trans_le full
  have H₀ : j.A.M.P.upper ≤ 2*j.A.M.P.upper := le_mul_of_one_le_left zero_le (by norm_num)
  have cold := H₀.trans (e.warm.trans date)
  have end₀ := e.enter.byTime
  have span := e.bound.trans (add_le_add_left date _)
  have visible (w) (l : w ∈ Set.Icc v t) := e.seen w ⟨date.trans l.1,l.2⟩
  have tests (w) (l : w ∈ Set.Icc v b) :
      guard j.M j.A.h (Gap15.near j.A x r) w true :=
    (e.tests _ (Or.inr ⟨r,rfl⟩) w ((date.trans l.1).trans_lt
      (lt_add_of_pos_right _ H)) (l.2.trans end₀)).2
  have lost := j.strong_loss fund cold span full end₀ visible tests old e.enter.run age
  obtain ⟨_,pair⟩ :=
    j.before_link fund cold span lt end₀ visible old e.enter.run age
  obtain ⟨sw,u,call,spent⟩ :=
    j.lost_read lt (tests b ⟨lt.le,le_rfl⟩) (fun w l => (old _ l).2.1) lost
  have order := lt_of_add_lt_add_right
    (((add_le_add_right H₀ v).trans full).trans_lt call.short)
  obtain ⟨m,addr,clear⟩ := pair u ⟨order.le,call.before⟩
  obtain ⟨i,g⟩ := j.open_loss m (Nat.ne_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) clear.2))
    (tests u ⟨order.le,call.before.le⟩) call lost
  have dir : i = r := by
    by_contra ne
    have h : i = !r := by cases i <;> cases r <;> first | rfl | exact (ne rfl).elim
    subst i
    apply g.2.2
    have back : Gap15.near j.A (Gap15.near j.A x r) (!r) = x := back_site _ _ _
    rw [back]
    exact swap _ _ r (old u ⟨order.le,call.before⟩)
  subst i
  exact ⟨u,order,sw,lost,call,spent,fun _ h => old _ ⟨order.le.trans h.1,h.2⟩,addr,g⟩

end FaceStart

end Stage
end
end Gacs.Paper.Frontier
