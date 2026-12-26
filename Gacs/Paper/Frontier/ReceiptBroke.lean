module

public import Gacs.Paper.Frontier.ReceiptFirstArrival

/-! §18.1. Retain the physical read and the entire earlier clear interval, allowing a pre-seed pending read. The interval is wall time, not a global sweep. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Fourteen Fifteen Seventeen
variable {s : Level} {S D : Type} {A : Scene s S D} {y : ℤ} {a b w v : Time}

theorem broke (r : MemberRun A y a b) {ack : S → Prop}
    (low : a ≤ w) (absent : ¬ack (A.h y w)) (date : w ≤ v) (last : v ≤ b)
    (present : ack (A.h y v)) :
    ∃ u t, w < t ∧ t ≤ v ∧ w < u + A.M.P.upper ∧
      PhysicalRead A y u t ∧ ¬ack (A.h y u) ∧ ack (A.h y t) ∧
      switch A.h y t ∧ ∀ d ∈ Set.Ico w t, ¬ack (A.h y d) := by
  have r₀ := r.ground
  obtain ⟨t,wt,tv,sw,first,asYet⟩ := firstExit r₀.regular.right r₀.regular.finite
    (P:=fun z => ¬ack z) date absent (not_not.mpr present)
  obtain ⟨u,z,h,_⟩ := prior r₀.regular.finite (zero_le.trans_lt wt) sw
  have m := max_lt wt h.1
  have active := r.run.occupied _ (low.trans (le_max_left _ _)) (m.le.trans (tv.trans last))
  have before := throughout r₀.regular.right h (le_max_right w u) m
  have previous := asYet _ (le_max_left _ _) m
  rw [before] at active previous
  obtain ⟨d,ud,dt,tn,eq,observed⟩ := observation r₀.tests r₀.regular.right
    r₀.regular.finite z h active (r.tests t ⟨low.trans wt.le,tv.trans last⟩)
  have firstAt : d < t :=
    (lt_add_of_pos_right _ (by have := A.M.P.pos; positivity : 0 < A.M.P.lower/4)).trans_le dt
  refine ⟨d,t,wt,tv,wt.trans tn,⟨firstAt,tn,observed,?_,?_⟩,eq.symm ▸ previous,
    not_not.mp first,sw,fun d stamp => asYet d stamp.1 stamp.2⟩
  · exact fun z lo hi => (throughout r₀.regular.right h (ud.le.trans lo) hi).trans eq.symm
  exact fun z lo hi changed => hi.not_ge (h.2.2 z (ud.trans lo) changed)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

