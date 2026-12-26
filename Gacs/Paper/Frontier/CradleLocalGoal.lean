module

public import Gacs.Paper.Frontier.CradleSheet
public import Gacs.Paper.Frontier.HueCarryGoal

/-! §21.12. Lower print inspection for the births that supply FirstHue.LocalInk. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open SelfOrg
abbrev lower {p : Design} {δ : ℝ} (r : Rise p δ) : Stage p δ :=
  ⟨r.m,r.n,r.w,r.localInput.init,r.localInput.level⟩

/-- Any one of the possible sources for the upper colour has a
completely inspected lower body over the entire printing interval.
This is a deduction from the existing local event of §21.12. -/
def LocalGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Rise p δ) {o : ℤ} {a t : Time},
    |o-r.x| ≤ 198*Lift21.big p.plan r.n →
    t ≤ start p.plan (r.n+1) →
    2*(lower r).s.high ≤ a → t ≤ a+reachSpan (lower r).s →
    Survey (lower r) o a t

end
end Gacs.Paper.Frontier.Cradle.Splice

