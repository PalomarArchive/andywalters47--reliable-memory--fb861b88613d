module

public import Gacs.Paper.Gap15.ClockOriginWord

/-! G · §19.5 → §20.2. Structural stamps cover the interval from the initial accepted word through the end of the wait. -/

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


theorem sustained : ∃ u, u ≤ e.u ∧ captures j.r j.h e.y u ∧
    linkedDates j.r j.h e.y u e.v ∧
    ∃ b, e.Record e.u u b := by
  obtain ⟨u,b,prev⟩ := e.recalled le_rfl e.order
  refine ⟨u,prev.order,prev.word.1.1,?_,b,prev⟩
  intro t date
  rcases le_total t e.u with h|h
  · exact prev.linked _ ⟨date.1,h⟩
  obtain ⟨k,g,_⟩ := e.member_at h date.2
  rcases le_total u k with l|l
  · exact ⟨k,l,g.1,g.2.1,g.2.2.1⟩
  exact ⟨u,le_rfl,date.1,g.2.1.trans_le (add_le_add_left l _),prev.word.1.1.1⟩

end Stage.Pending

end
end Gacs.Paper.Frontier
