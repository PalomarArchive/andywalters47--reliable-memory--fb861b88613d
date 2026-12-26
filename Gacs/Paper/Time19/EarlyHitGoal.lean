module

public import Gacs.Paper.Time19.FromStamp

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

variable (g : Goal) {j : Stage (installed g) g.val} (e : j.Task)

/-- The paid harvest excludes every later hit on the narrow body.
A first capture excludes every earlier hit that can spoil the warm row. -/
def EarlyHit :=
  ∃ t, e.u < t ∧ t ≤ e.a+6*j.s.high ∧ ∃ z : ℤ,
    e.x-9*j.s.B ≤ z ∧ z < e.x+j.s.next.B+9*j.s.B ∧ j.h z t ∈ j.L.L.bad

def DryStrip : Prop :=
  ∀ g (j : Stage (installed g) g.val) (e : j.Task), j.startBirth →
    Fresh g e → Occupied g e → ¬EarlyHit g e →
    3*j.s.high ≤ e.u ∧ j.rimClear e.x (seedAt j.s e.u) e.v ∧
    j.pitchGuard e.x (seedAt j.s e.u) e.v ∧ ∃ h, Period g e h

end
end Gacs.Paper.Frontier.Time19
