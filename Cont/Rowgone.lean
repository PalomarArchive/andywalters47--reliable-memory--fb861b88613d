module

public import Cont.Hotword
public import Cont.Germout

/-! **The rows which overlap the target leave**, conversions included. A conversion near the first date of the test is one of growth
cells, because the germ of z would stand on the row o of the sender. So it has a word (`Flanked.word`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z o : ℤ} {lo lo' lo₁ : Time} {a N M : ℕ}

/-- The row o has a claim near each date from b on: at most 10^12 Q upper dwells and at least 2700 Q before it. -/
def sentinel {p : Design} {d : ℝ} (j : Stage p d) (o : ℤ) (a b N : ℕ) : Prop :=
  ∀ h, b ≤ h → h ≤ N → ∃ m i, claim j o i (date a m) ∧ m+2700*(j.s.Q*highN j.s) ≤ h ∧ h ≤ m+1300000000000*(j.s.Q*highN j.s)

end
end Gacs.Paper.SteadyBirth
