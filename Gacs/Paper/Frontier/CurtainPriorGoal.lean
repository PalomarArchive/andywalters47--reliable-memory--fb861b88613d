module

public import Gacs.Paper.Frontier.DuetArrival

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}


/-- The clean neighbourhood on an unmasked pitch extends back
through both settling dwells of the actual capture. -/
def SeedGoal : Prop :=
  ∀ {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow} {k a},
    captures j.r j.h e.y e.u → a+2*j.s.high = e.u → e.u ≤ e.v →
    Stage.inside j.s k radius → j.cleanStrip e.y k radius e.u e.v →
    j.cleanStrip e.y k radius a e.v

/-- Preserve one common mask for all interrupted passes, from the
original capture itself through the end of the six passes. -/
def PriorGoal : Prop :=
  ∀ {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow} {i t r},
    Scale j.s.plan r → Lift21.wideEnough ≤ j.s.plan.R → j.s.plan.h = 129 →
    Ascent e i t → captures j.r j.h e.y e.u →
    ∃ scar : Fin 2 → ℕ, scar 0 = 0 ∧ ∀ p, Twenty.outside scar p → p < checks j.s + 8 →
      ∀ bit, bit < 54*j.s.P → carries e (54*j.s.P*p+bit) e.u t

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

