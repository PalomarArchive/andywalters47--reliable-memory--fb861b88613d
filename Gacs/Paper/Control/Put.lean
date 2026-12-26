module

public import Gacs.Paper.Control.Step

/-! §19 writes the result track when committing an occupied control output. The program can carry other tracks in its physical alphabet. The control projections are independent of that simultaneous result write. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level}

def put (d : D s) (x : Decision) : D s :=
  if d.kind = .vac then d else {d with result := x}

variable (d : D s) (x : Decision)

/-- A write-back of the same programmed bits leaves the entire record unchanged. -/
theorem put_id : put d d.result = d := by unfold put; split <;> rfl

/-- On an occupied result the program may supply any bits on its designated track. -/
theorem put_result (a : d.kind ≠ .vac) : (put d x).result = x := by
  rw [put,ite_eq_right a]

/-- The payload write leaves the type-checked Cell record unchanged. -/
theorem put_core : (put d x).core = d.core := by unfold put; split <;> rfl

/-- The payload write leaves the time mark unchanged. -/
theorem put_tick : (put d x).tick = d.tick := by unfold put; split <;> rfl

/-- The payload write leaves the occupancy kind unchanged. -/
theorem put_kind : (put d x).kind = d.kind := by unfold put; split <;> rfl

/-- The payload write leaves the actor and repair record unchanged. -/
theorem put_repair : (put d x).repair = d.repair := by unfold put; split <;> rfl

/-- The payload write leaves the two receiver clocks unchanged. -/
theorem put_station : (put d x).station = d.station := by unfold put; split <;> rfl

/-- The payload write leaves the vacancy-side request unchanged. -/
theorem put_req : (put d x).req = d.req := by unfold put; split <;> rfl

/-- The payload write leaves the signed pulse bit unchanged. -/
theorem put_raise : (put d x).raise = d.raise := by unfold put; split <;> rfl

/-- The payload write leaves the delayed clearing counter unchanged. -/
theorem put_release : (put d x).release = d.release := by unfold put; split <;> rfl

/-- The payload write leaves the exposure timer unchanged. -/
theorem put_markWait : (put d x).markWait = d.markWait := by unfold put; split <;> rfl

/-- The payload write leaves the 15.1 death timer unchanged. -/
theorem put_slow : (put d x).slow = d.slow := by unfold put; split <;> rfl

/-- The payload write leaves the 14.20 wait unchanged. -/
theorem put_passive : (put d x).passive = d.passive := by unfold put; split <;> rfl

/-- The payload write leaves the shared Die clock unchanged. -/
theorem put_death : (put d x).death = d.death := by unfold put; split <;> rfl

/-- The payload write leaves the stored actor unchanged. -/
theorem put_actor : (put d x).actor = d.actor := by unfold put; split <;> rfl

/-- The payload write leaves the germ fields unchanged. -/
theorem put_sprout : (put d x).sprout = d.sprout := by unfold put; split <;> rfl

@[simp] theorem put_residence : (put d x).residence = d.residence := by
  unfold put
  split <;> rfl

attribute [simp] put_core put_tick put_kind put_repair put_station put_req
attribute [simp] put_raise put_release put_markWait put_slow put_passive put_death put_actor put_sprout

end
end Gacs.Paper.Control
