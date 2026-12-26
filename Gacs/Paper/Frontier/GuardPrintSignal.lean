module

public import Gacs.Paper.Frontier.GuardPrintPulse
public import Gacs.Paper.Frontier.TimeRelay

@[expose] public section

namespace Gacs.Paper.Frontier.GuardPrint
/-- The actual Finish premise yields a surviving sampled pulse, using
the proved non-vacancy only on the event that the induction reaches. -/
theorem signal : Signal :=
  fun run done clock => Time19.relay (Time19.viaCommit run done) clock run
#print axioms signal
end Gacs.Paper.Frontier.GuardPrint

