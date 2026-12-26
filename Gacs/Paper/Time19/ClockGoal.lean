module

public import Gacs.Paper.Time19.Chosen
public import Gacs.Paper.S20.Clock

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

/-- Existing G clock at the occupied lower stage. Only its ongoing test is used. -/
def GClock : Prop :=
  ∀ g (j : Stage (installed g) g.val), j.startBirth → Twenty.Clock j.r j.h j.c j.M

def WideIsland : Prop :=
  ∀ {D : Design} {δ : ℝ} (j : Stage D δ) (e : j.Task), e.oneIsland →
    Twenty.guarded j.r j.h e.x e.a true

def StopEarly : Prop :=
  GClock → ∀ g (j : Stage (installed g) g.val) (e : j.Task) h, j.startBirth →
    EarlyHit g e → Restored e h → WindowCost.protectedPrefix j e.x h e.v

def ClockCopy : Prop :=
  GClock → ∀ g (j : Stage (installed g) g.val) (e : j.Task) h, j.startBirth →
    Occupied g e → EarlyHit g e → Restored e h → Reprint g e h

def FromClock : Prop := GClock → Dispatch → Seeded → Draw patient

end
end Gacs.Paper.Frontier.Time19
