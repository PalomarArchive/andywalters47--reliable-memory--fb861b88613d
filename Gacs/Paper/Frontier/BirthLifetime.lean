module

public import Gacs.Paper.Frontier.BirthLifetimeGoal

/-! One visible issuer satisfies the verified left bid and same-date occupancy. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Newborn
open MeasureTheory Eleven Twelve Thirteen Fourteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
variable {p : Design} {d : ℝ} (j : Stage p d) (e : j.Born)

theorem recorded : RecordedGoal := by
  intro p d j e origin
  rcases origin with witness|isolated
  · have someArm : ∃ w, LeftArm j e w := ⟨witness.choose,witness.choose_spec.1⟩
    let w := sender j e
    have chosen : LeftArm j e w ∧ survives j e w.1 := by
      unfold w sender
      rw [dite_eq_left someArm,pick,dite_eq_left witness]
      exact witness.choose_spec
    obtain ⟨⟨_,act,_,_,old⟩,future⟩ := chosen
    have direct : (input j e).side w.1 = w.2 := by simp [input,w]
    have other : (input j e).side (!w.1) = j.U.L.vacancy.vac := by simp [input,w]
    refine Or.inl ⟨w.1,other,?_,?_,future⟩
    · change (input j e).side w.1 ∉ _
      rw [direct]; exact act
    · change ∃ u, u < e.v ∧ ∀ t, u < t → t < e.v →
        shows j.r j.h (Ten.shift e.x w.1 j.s.next.B) t ((input j e).side w.1)
      rw [direct]; exact old
  exact Or.inr isolated

end
end Gacs.Paper.Frontier.Newborn

