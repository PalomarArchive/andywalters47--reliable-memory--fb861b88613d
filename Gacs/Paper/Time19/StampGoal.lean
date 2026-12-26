module

public import Gacs.Paper.Time19.Earliest
public import Gacs.Paper.Frontier.WorkBandProtected

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

open Stage.WindowCost Stage.WindowCost.LiveWindow FinishSpan
variable {b d y : Time} {n i k : ℕ}

/-- First alarm of a second Compute after the first high marker.
Only the one-island bound is paid off the body, so the observations
must be selected away from it. -/
def Stamp : Prop :=
  ∀ {D : Design} {δ : ℝ} (j : Stage D δ) o a u lo b t,
    LiveWindow j o lo b t (j.s.Q/2) → 400000000 ≤ j.s.plan.R →
    Twenty.guarded j.r j.h o a false → a ≤ u → u+j.s.next.low ≤ b →
    t ≤ a+2*j.s.next.high → Alarm j o b t →
    ∃ c ∈ Set.Ioo b t, captures j.r j.h o c

def NoOverwrite : Prop :=
  ∀ g (j : Stage (installed g) g.val) (e : j.Task) h, j.startBirth →
    Occupied g e → 3*j.s.high ≤ e.u →
    j.rimClear e.x (seedAt j.s e.u) e.v → j.pitchGuard e.x (seedAt j.s e.u) e.v →
    Period g e h → Printed g e h

def FromStamp : Prop := Stamp → NoOverwrite

end
end Gacs.Paper.Frontier.Time19
