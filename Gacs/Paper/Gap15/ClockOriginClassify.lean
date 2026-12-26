module

public import Gacs.Paper.Gap15.ClockOriginBreak

/-! G · §19.5 → §20.2. A word already stored at the start of a disputed wait admits the same short physical list even when the strike arrives before the wait or straddles the capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem cause (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (cost : 3*j.s.high ≤ w) (early : e.roomAt w) :
    e.Cause w := by
  have left : leadIn j.s w ≤ w := tsub_le_self
  have band := d.guard room debt
  by_cases dry : j.clearBand e.y (leadIn j.s w) e.v
  · obtain ⟨t,h⟩ := d.dry_dissent f room debt cost early dry
    exact .first t h
  have hit : ∃ z q, j.strike e.y (leadIn j.s w) e.v z q := by
    unfold clearBand at dry
    push Not at dry
    obtain ⟨z,g,q,l,h,bad⟩ := dry
    exact ⟨z,q,g,l,h,bad⟩
  obtain ⟨b,u,_,stop,jump,span,clear,tail⟩ :=
    (j.split_band band (left.trans d.order)).resolve_left dry
  rcases le_or_gt b w with soon|late
  · have qr : max w u ≤ w+36*j.s.high := max_le le_self_add (span.trans (add_le_add_left soon _))
    have ok : j.clearBand e.y (max w u) e.v :=
      fun z g q l h => tail z g q ((le_max_right _ _).trans_lt l) h
    rcases d.launch f room debt cost early (le_max_left _ _) qr ok with fault|vote
    · exact .initial _ fault
    exact .divide w _ le_rfl (le_max_left _ _) qr ok (.inl rfl) vote
  exact d.before_island f room debt cost early hit late.le stop jump span
    (clear.resolve_left fun h => late.not_ge (h.le.trans left)) tail

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
