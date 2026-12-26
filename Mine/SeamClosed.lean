module

public import Mine.LipFinal
public import Mine.FrameSeam

/-! §17.2. The clocks of a seam, with nothing assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
theorem long_clocks_hold : LongClocks := long_clocks Stage.rim_bound

/-- relight's exact statement from the late losses, the near ends and the wide strikes. -/
theorem actual_of_open (one : TracesL) (three : NearTipL) (four : WideStrike) : actualOn ‹_› :=
  actual_of_rim one Stage.rim_bound three four
end Gacs.Paper.Frontier.GTargets
