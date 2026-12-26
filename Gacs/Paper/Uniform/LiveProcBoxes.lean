module

public import Gacs.Paper.Uniform.LiveProcRefresh

/-! §19.11. The symbolic Load, Fill, Restore, and two end
displays leave the selected scalar registers intact. Nothing
here assumes that any payload value was delivered correctly. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve
open scoped Classical
noncomputable section

namespace Proc

open Twenty

variable (v : Visit) {n w : ℕ} (c : Command v.s n w) (k : ℕ)

theorem box (j : Box v.s) : acts (v.doOne c j k) id := by
  unfold Visit.doOne
  dsimp only
  split
  · rename_i a
    split
    · exact rest
    have e : k/(20*v.s.Q) < 3 := by
      have := (stages v.s).1
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      omega
    apply travel
    apply single
    apply tag <;> unfold Slot.toUpdate <;> generalize k/(20*v.s.Q) = u at * <;> omega
  split
  · split
    · apply spare;apply other
      unfold saved Live.answer low Slot.box Slot.updated
      decide
    exact rest
  apply travel; apply single; apply tag <;> decide

theorem fill : acts (v.fillBank c k) id := by
  unfold Visit.fillBank
  dsimp only
  split
  · apply box
  exact rest

theorem prepareLoad : acts (v.stage c k) id := by
  unfold Visit.stage
  split
  · exact rest
  split
  · exact travel (bulk _ _ _ _ _ _ (by decide) (by decide))
  apply packed

theorem read (r : ℕ) : acts (v.readBack c r k) id := by
  unfold Visit.readBack
  split
  · exact rest
  split
  · apply travel; apply single; apply tag <;> decide
  apply packed

theorem restored : acts (v.restore c k) id := by
  unfold Visit.restore
  split
  · exact rest
  exact travel (bulk _ _ _ _ _ _ (by decide) (by decide))

theorem exported : acts (v.displays k) id := by
  unfold Visit.displays
  split
  · apply travel
    apply bulk
    · unfold Slot.temp;omega
    unfold Slot.temp
    cases decide (60*v.s.Q ≤ k) <;> decide
  exact rest

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
