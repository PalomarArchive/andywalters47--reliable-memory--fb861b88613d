module

public import Cont32.Bridge
public import Gacs.Paper.Frontier.HueClose

/-! The color field on every ground, from the proof of #7162, and Theorem 3.2 from growth alone. -/

@[expose] public section

#carry Gacs.Paper.Frontier.originTraceProved

namespace Cont32

theorem origin (G : Ground) : Carried.Gacs.Paper.Race.OriginTrace G :=
  fun g r init _ => Carried.Gacs.Paper.Frontier.originTraceProved G g r init

/-- Theorem 3.2 from the block form of growth on every ground. It is the only premise. -/
theorem theorem32_grow (grow : ∀ G : Ground, Carried.Gacs.Paper.Race.BlockGrowth G) : Gacs.Paper.Continuous.Target :=
  theorem32_blocks grow origin

#print axioms origin
#print axioms theorem32_grow
end Cont32
