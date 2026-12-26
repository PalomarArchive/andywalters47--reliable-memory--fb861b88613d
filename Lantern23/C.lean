module

public import Lantern23.Pin
public import Lantern23.KeepSignal
public import Gacs.Paper.Frontier.WorkBandMaintained

/-! The installed update writes all four lanes on the decision call. Between
decisions its two permissions and colour use the same authorised neighbours
as the propagation proof. The argument concerns the actual slot in SoundRest. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage WorkBand Soundings Soundings.Cove
open Control.Lantern
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 2400000

theorem written_lanes {g : Goal} (j : MachineStage g) : Relay.Written j := by
  intro l d step member kept early
  have alive : d.kind ≠ .vac := by rw [kept];decide
  refine ⟨?_,?_⟩
  · obtain ⟨_,rfl⟩ := step.on alive
    unfold Control.put; split <;> rfl
  intro x
  cases x with
  | none =>
    exact WorkBand.Decision.tone step member kept early
  | some k =>
    have grow := WorkBand.Decision.growth step member kept early
    have point := congrArg (fun m : Bool → Bool => m k) grow
    by_cases test : (Control.cells l).center.age.val = j.s.process
    · rw [ite_eq_left test] at point
      rw [ite_eq_left (show l.center.2.core.val.age.val = j.s.process from test)]
      exact point
    rw [ite_eq_right test] at point
    rw [ite_eq_right (show l.center.2.core.val.age.val ≠ j.s.process from test)]
    exact point

theorem lantern_case : LanternCase := by
  intro g j init e r p hot
  exact Relay.settled p (onFlag p.s) (onWriter p.s) (written_lanes j) hot

#print axioms written_lanes
#print axioms lantern_case
end
end Gacs.Paper.Frontier.Cradle.Glass
