module

public import Race33.RingRace
public import Gacs.Paper.Frontier.HueClose

@[expose] public section

namespace Gacs.Paper.RingRace
/-- **Theorem 3.1 with both parts, by one rule, from growth in blocks alone.** -/
theorem full_grow (grow : Race.BlockGrowth) : Strong.Full.FullTarget :=
  full grow fun g r init _ => Frontier.originTraceProved g r init
end Gacs.Paper.RingRace
#print axioms Gacs.Paper.RingRace.full_grow
