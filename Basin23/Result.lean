module

public import Basin23.Case
public import Basin23.Consumer

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet.FirstInk

theorem origin_of_basin_rest
    (clock : ∀ g (j : MachineStage g), j.startBirth → Twenty.Clock j.r j.h j.c j.M)
    (finish : ∀ g (j : MachineStage g) (init : j.startBirth), Harbor.installed j init)
    (rest : BasinRest) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.New, Newborn.originAt j e :=
  use_basin basin_case clock finish rest

end Gacs.Paper.Frontier.Cradle.Glass
