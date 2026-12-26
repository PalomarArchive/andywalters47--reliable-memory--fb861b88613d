module

public import CheckFlow25
public import CheckLine25

/-! The continuous-time statement with rates chosen after the error tolerance.
The transfer uses the same schedule as the completed discrete proof. -/

@[expose] public section

#carry Gacs.Paper.Race.blockGrowth

namespace Gacs

/-- The 3.1 plan is available on every ground required by the continuous construction. -/
theorem growth_on_all_grounds (G : Cont32.Ground) : Carried.Gacs.Paper.Race.BlockGrowth G :=
  Carried.Gacs.Paper.Race.blockGrowth G

/-- Gács 3.2 with one rate matrix for each required accuracy.
This leaves the stronger single-matrix quantifier order separate. -/
theorem theorem32_per_tolerance : Paper.Continuous.Target :=
  Cont32.theorem32_grow growth_on_all_grounds

end Gacs
#check (Gacs.growth_on_all_grounds : ∀ G : Cont32.Ground, Carried.Gacs.Paper.Race.BlockGrowth G)
#check (Gacs.theorem32_per_tolerance : Gacs.Paper.Continuous.Target)
#print Gacs.Paper.Continuous.Target
#print axioms Carried.Gacs.Paper.Race.blockGrowth
#print axioms Gacs.growth_on_all_grounds
#print axioms Gacs.theorem32_per_tolerance
