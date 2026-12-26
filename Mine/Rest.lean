module

public import Mine.TracesDoom
public import Mine.NearLeeInput
public import Mine.NearQuiet

/-! relight's exact statement from everything that is still open, on the machine with all rule changes. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
/-- Strikes near an end, from their open parts. -/
theorem near_tip_of_lee (a : NearLate) (b : NearBandLate) (b' : NearEndLee) (c : NearGaps)
    (d : NearEndSeams) : NearTipL :=
  near_tip_of_clocks (near_held_of (near_still_of_late a)
    (near_edge_slots_of_calm b (near_end_calm_of_lee b')))
    (near_clocks_of_gaps c) d

/-- An older route, kept for reference: `NearBandLate` and `NearEndLee` look false in simulation.
`TiedInput` covers every strike away from the ends; the other five cover the ends. -/
theorem actual_of_rest (work : TiedInput) (a : NearLate) (b : NearBandLate) (b' : NearEndLee)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_tied work (near_tip_of_lee a b b' c d)
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_rest
