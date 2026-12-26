module

public import Cont.Ripens
public import Cont.Vacate2
public import Cont.Marked2

/-! **The end of a retired row, counted from its low start.** `brisk` needed `EndsLoose`, a condition on the outer neighbours. With the
joint clock of the row and its arms (`row_climbs`) the condition is gone; the record starts at the low start of the row. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open Stage.Pending Stage.Ballot WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N r m m₀ T : ℕ} {t c lo hi : Time}

/-- Dates from the start of a record to the last age of every pitch, and the reading of the centre there. -/
def spentN (j : Stage p d) : ℕ := (132*(j.s.U-2)+1550*j.s.Q+1300)*highN j.s+2*highN j.s

/-- **The retired row on a clean strip of any length: BARE or HOT.** Only the last part, where the strip settles, has the length of a
settling strip. -/
theorem Clean.retired_long (C : Clean j z a (highN j.s+(m₀+T+stripN j 0))) (wide : 160000000000000000 ≤ j.s.Q)
    (early : highN j.s ≤ m₀) (base : Fresh j z (a+highN j.s) m₀) (late : 43*highN j.s ≤ m) (pm : m+highN j.s ≤ m₀)
    (pre : ∀ i, m ≤ i → i ≤ m₀ → whole j z (a+highN j.s) i) (thaw : Thaw j z (a+highN j.s) m m₀ (m₀+T))
    (brisk : Window j z (a+highN j.s) (m₀+T) → Brisk j z (a+highN j.s) m₀ T) :
    bare j z (date (a+highN j.s) (m₀+T+(highN j.s+Window.seekN j))) ∨
      ∃ h ≤ highN j.s+(m₀+T+stripN j 0), hot j z a h := by
  by_cases ex : ∃ h ≤ highN j.s+(m₀+T+stripN j 0), hot j z a h
  · exact .inr ex
  left
  have C₁ : Clean j z a (highN j.s+(m₀+T)) := C.part (m := 0) (by omega)
  have W₁ := C₁.work fun ⟨h,hN,on⟩ => ex ⟨h,by omega,on⟩
  have br := brisk W₁
  have nw : ¬whole j z (a+highN j.s) (m₀+T) := fun w => br (W₁.stuck' early base (by omega) late pm pre thaw le_self_add le_rfl w)
  have W := C.work ex
  have thaw' : Thaw j z (a+highN j.s) m m₀ (m₀+T+stripN j 0) := fun n mn nN wh => by
    rcases le_or_gt n (m₀+T) with h|h
    · exact thaw n mn h wh
    · exact (nw (wh (m₀+T) (by omega) (by omega))).elim
  have P : Clean j z (a+(highN j.s+(m₀+T))) (stripN j 0) := C.part (by omega)
  have e (i : ℕ) : date (a+(highN j.s+(m₀+T))) i = date (a+highN j.s) (m₀+T+i) := by
    rw [SteadyBirth.date_shift,SteadyBirth.date_shift,Nat.add_assoc]
  have sN : stripN j 0 = highN j.s+warmup j+Window.seekN j := by unfold stripN; omega
  rcases P.settles (S := 0) wide (strip_short (Nat.zero_le _)) (Nat.zero_le _) (by omega) with ⟨q,qK,_,wh|br'⟩|⟨h,hN,on,_⟩
  · exfalso
    have w : whole j z (a+highN j.s) (m₀+T+q) := by
      have := wh q le_rfl (by omega)
      unfold whole touch at this ⊢
      simpa only [e] using this
    have st := W.stuck' early base (by omega) late pm pre thaw' (n := m₀+T+q) (by omega) (by omega) w
    exact br fun i mi ie => st i mi (by omega)
  · rw [← e]
    exact br' _ qK (by omega)
  · exact (ex ⟨highN j.s+(m₀+T)+h,by omega,hot_shift.mp on⟩).elim

end
end Gacs.Paper.SteadyBirth
