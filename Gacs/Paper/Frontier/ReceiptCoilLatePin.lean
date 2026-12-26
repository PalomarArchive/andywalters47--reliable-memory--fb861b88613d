module

public import Gacs.Paper.Frontier.MarchRise

/-! VERIFIER #4309. §16.4 → §§18–19.4 → commonLatch. Relative service even
after the start of contraction. No change to the physical March rule. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

/-- Supply the dated rises used to distinguish a fresh posting from
a spent matching label. Unlike BodyStrip.relativeRise the member need
not start below stopAt. The four local inputs are an interior pitch on
a BodyStrip, startup margin, 12000 Q high dwells and coverage to the end.
The field still needs that donor strip on the contact, the physical
route through the prefix, treatment of the silent gap including Finish,
and joint compatibility of observed words and tags. -/
def LateRiseTarget : Prop :=
  ∀ {p : Design} {e : ℝ} {j : Stage p e} {o : ℤ} {a b w t : Time} {i n : ℕ},
  j.BodyStrip o a b i → n < j.s.Q → EarlyStrip.margin j a ≤ w →
  w + 12000*(j.s.Q:Time)*j.s.high ≤ t → t ≤ b →
  (stateRow j.r j.h o w n).age.val < (stateRow j.r j.h o t n).age.val

end
end Gacs.Paper.Frontier.Stage
