module

public import Inlet23.Payment

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass

theorem inlet_case : InletCase := by
  intro g j init e r long none
  exact Inlet.capture init long none

end Gacs.Paper.Frontier.Cradle.Glass
