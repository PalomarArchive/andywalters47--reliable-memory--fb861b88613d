module

public import Gacs.Paper.Frontier.TimeRelayGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
theorem relay : RelayGoal :=
  fun bank clock run => fromClock bank clock (fun g j init c => run.closed g j init c)
end Gacs.Paper.Frontier.Time19
