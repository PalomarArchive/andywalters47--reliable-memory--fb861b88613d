module

public import Race.Calendar
public import Race.HueJoin25
public import Race33.RingHue

@[expose] public section

namespace Gacs

/-- Gács 3.1 on the infinite line, with no growth or color hypothesis. -/
theorem theorem31 : Strong.Target :=
  Paper.Race.HueJoin25.line Paper.Race.blockGrowth

/-- The same construction on the line and on finite rings.
The finite statement includes the elapsed-time factor from the proof. -/
theorem theorem31_with_rings : Strong.Full.FullTarget :=
  Paper.RingRace.full_grow Paper.Race.blockGrowth

end Gacs

