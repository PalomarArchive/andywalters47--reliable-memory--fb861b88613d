module

public import Race.Goal
public import Gacs.Paper.Frontier.HueClose

/-! Join the block formulation in the growth handoff to the existing color proof. -/

@[expose] public section

namespace Gacs.Paper.Race.HueJoin25

/-- Every evaluated start has the required color provenance. Hue24 proves
the conclusion even without the evaluation argument. -/
theorem origin : OriginTrace :=
  fun g r init _ => Frontier.originTraceProved g r init

/-- Block growth alone now suffices for the line under rectangle noise. -/
theorem wide (grow : BlockGrowth) : SelfOrg.WideTarget :=
  blockWideTarget grow origin

/-- The same remaining input suffices for the pinned line statement. -/
theorem line (grow : BlockGrowth) : Gacs.Strong.Target :=
  target' grow origin

end Gacs.Paper.Race.HueJoin25
