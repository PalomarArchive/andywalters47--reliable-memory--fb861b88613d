module

public import Gacs.Paper.Time19.FromClock
public import Gacs.Paper.Frontier.ShelterBind

/-! The physical G clock, recovery and start are supplied by
the joint caller. The two-switch pulse needs no history of the exterior arms. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
def RelayGoal : Prop :=
  ClockCopy → GClock → GTargets.actual → Seeded → Draw patient
end Gacs.Paper.Frontier.Time19
