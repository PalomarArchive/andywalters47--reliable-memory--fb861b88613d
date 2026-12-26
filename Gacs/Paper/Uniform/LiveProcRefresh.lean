module

public import Gacs.Paper.Uniform.LiveProcSlice

/-! §19.10. Refresh and Update leave all narrow Process registers
unchanged, on either branch of the physical slot schedule. The
upper bound on age prevents a slide from aliasing a shared slot. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve
open scoped Classical
noncomputable section

namespace Proc


theorem other {j : ℕ} (e : ¬saved j) (x : Act) : unchanged (fun o => o.act j x) := by
  intro o h k z
  have neq : k ≠ j := fun a => e (a ▸ z)
  simp only [action,Orders.act,ite_eq_right neq]
  exact h k z

theorem tallyElse {n : ℕ} (l : n ≠ 4) (r : n ≠ 54) (src : ℕ) :
    acts (tally n src) id := by
  apply spare
  intro o h
  have pass (b : Bool) : ¬ saved (Slot.box n b) := by
    intro x; exact tag l r b _ x rfl
  exact other (pass true) _ _ (other (pass false) _ _ h)

variable (v : Visit) (i k : ℕ)

theorem start : acts (v.putFirst k) id := by
  rw [Visit.putFirst]
  split
  · exact travel (double _ _ _ _ _ _ _ (by decide) (by decide))
  exact travel (bulk _ _ _ _ _ _ (by decide) (by decide))

theorem get : acts (v.nextSlice i k) id := by
  unfold Visit.nextSlice
  split
  · exact travel (bulk _ _ _ _ _ _ (by decide) (by decide))
  split
  · exact travel (double _ _ _ _ _ _ _ (by decide) (by decide))
  exact rest

theorem slide (h : k < 80*v.s.Q) : acts (v.slide i k) id := by
  unfold Visit.slide
  split
  · exact rest
  have e : k/(40*v.s.Q) < 2 := by
    have := (stages v.s).1
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    omega
  apply travel
  apply double
  · change 22+k/(40*v.s.Q) ≠ 4
    generalize k/(40*v.s.Q) = u at *;omega
  · change 22+k/(40*v.s.Q) ≠ 54
    generalize k/(40*v.s.Q) = u at *;omega

theorem bulkSlice (update : Bool) (r : ℕ) : acts (v.slice update r k) id := by
  unfold Visit.slice
  dsimp only
  split_ifs <;> exact rest

theorem packet (update : Bool) (e : k < v.cycle update) : acts (v.onePacket update i k) id := by
  unfold Visit.onePacket
  dsimp only
  split
  · split
    · exact get v i k
    exact travel (bulk _ _ _ _ _ _ (by decide) (by decide))
  split
  · apply bulkSlice
  split
  · apply tallyElse <;> split <;> decide
  split
  · apply travel
    apply bulk <;> split <;> decide
  split
  · apply slide
    unfold Visit.cycle at e
    split at e <;> omega
  exact rest

theorem refresh (update : Bool) : acts (v.repair update k) id := by
  unfold Visit.repair
  dsimp only
  split
  · split
    · apply start
    exact rest
  split
  · exact rest
  apply packet;omega

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
