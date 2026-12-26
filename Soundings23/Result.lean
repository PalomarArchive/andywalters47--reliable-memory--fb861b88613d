module

public import Soundings23.Consumer
public import Soundings23.Case

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet.FirstInk

theorem sounding_case : SoundingCase := by
  intro g j init seen clock finish e unlinked other short survey wet strike
  exact Soundings.resolve clock finish strike

theorem origin_of_sounding_rest
    (clock : ∀ g (j : MachineStage g), j.startBirth → Twenty.Clock j.r j.h j.c j.M)
    (finish : ∀ g (j : MachineStage g) (init : j.startBirth), Harbor.installed j init)
    (rest : SoundingRest) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.New, Newborn.originAt j e :=
  use_sounding sounding_case clock finish rest

end Gacs.Paper.Frontier.Cradle.Glass
