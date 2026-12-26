module

public import Gacs.Paper.Time19.DryStrip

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

/-- Supplied by GTargets.actual.closed in the joint caller. -/
def Dispatch : Prop :=
  ∀ g (j : Stage (installed g) g.val), j.startBirth →
    ∀ c : j.Closed, c.window.recovery

def afterStorm (e : j.Task) := e.u + 61000000*j.s.high

structure Restored (e : j.Task) (h : Time) : Prop where
  strip : j.RimStrip e.x (afterStorm e) h (j.s.Q/2)
  dry : j.rimClear e.x (afterStorm e) e.v
  safe : j.pitchGuard e.x (afterStorm e) e.v
  young : 4 * heightAt j e.x (j.s.Q/2) (afterStorm e) ≤ 3*j.s.Q+17000000000
  paid : afterStorm e + (lead j.s:Time)*j.s.high ≤ h
  elapsed : e.u + j.s.next.low ≤ h
  high : ¬j.belowAt e.x (j.s.Q/2) h
  stop : h ≤ e.v

def RepairGoal : Prop :=
  Dispatch → ∀ g (j : Stage (installed g) g.val) (e : j.Task), j.startBirth →
    Fresh g e → Occupied g e → EarlyHit g e → ∃ h, Restored e h

end
end Gacs.Paper.Frontier.Time19
