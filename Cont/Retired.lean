module

public import Cont.Strip
public import Gacs.Paper.Frontier.DuetStockDates
public import Cont.Marked2

/-! **The retired row on a clean strip.** `Marked` and `Marked2` with the real `Clean` strip: the outcome `settles` is
`Clean.settles`, the window is `Clean.dry`, the tests are those of the strip. The strip of work is the clean strip without
its first upper dwell: `C : Clean j z a (highN j.s+N)`, and the dates are counted from `a+highN j.s`.

A whole row for S+1 dates soon after the fresh date is no fault: 4·S ≤ Q·highN, and the centre has more than Q-1 ages to
go, each of 131 calls at least. So STUCK is replaced here by a speed limit `Brisk`: the Q members under the order do not
all stand for T more dates. With it the row is BARE from T+highN+seekN dates after the fresh date, or the strip is HOT. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Frontier Stage Stage.Pending Stage.Ballot Stage.Doom WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section strip
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N m₀ S T : ℕ}

/-- The Q members under the order do not all stand from m₀ to m₀+T. -/
def Brisk (j : Stage p d) (z : ℤ) (a m₀ T : ℕ) : Prop := ¬Stuck j z a m₀ (m₀+T)

theorem hot_shift {m h : ℕ} : hot j z (a+m) h ↔ hot j z a (m+h) := by
  unfold hot
  simp only [date_shift]

/-- Without a conversion the strip of work is a window. -/
theorem Clean.work (C : Clean j z a (highN j.s+N)) (no : ¬∃ h ≤ highN j.s+N, hot j z a h) :
    Window j z (a+highN j.s) N :=
  (C.dry (m := highN j.s) (n := N) le_rfl le_rfl fun i _ iN on => no ⟨i,iN,on⟩).window

end strip

section receiver
variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {c T : Time}

end receiver
end
end Gacs.Paper.SteadyBirth
