module

public import Lane22.Result
public import Tide23.Locate

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000

/-- A single recent inner germ pays the final isolation interval
for the actual birth. No standing or earlier vacancy is assumed. -/
theorem recent_germ : GermCase := by
  intro g j _ _ e h
  exact Or.inr h.clear

theorem origin_of_germ_rest (rest : GermRest) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.New, Newborn.originAt j e :=
  origin_of_unlinked (restore_recent_germ recent_germ rest)

end
end Gacs.Paper.Frontier.Cradle.Glass
