module

public import Gacs.Paper.Frontier.RelayReal
public import Gacs.Paper.Frontier.RelayWire
public import Gacs.Paper.Frontier.RelayPhysical

/-! The installed program executes the spatial gate on every passage. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
theorem install : InstallGoal := realizes installedWire
end Gacs.Paper.Frontier.WorkBand.Loading.Adj