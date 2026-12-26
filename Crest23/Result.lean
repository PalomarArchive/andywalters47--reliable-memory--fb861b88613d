module

public import Tide23.Result
public import Crest23.Cut
public import Crest23.Far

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

/-- After the linked case, every remaining history has a true last
owner within nine million half reads of this birth. -/
theorem short_owner : OwnerCase := by
  intro g j init seen e unlinked _
  obtain ⟨x,b,owner,cut⟩ := owner_cut (e:=e) init seen unlinked
  exact ⟨x,b,owner,Crest.owner_date (e:=e) init owner cut⟩

theorem origin_of_owner_rest (rest : OwnerRest) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.New, Newborn.originAt j e :=
  origin_of_germ_rest (restore_short_owner short_owner rest)

end
end Gacs.Paper.Frontier.Cradle.Glass
