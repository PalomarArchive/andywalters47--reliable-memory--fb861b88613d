module

public import Shoal23.Thin
public import Shoal23.Exclude
public import Shoal23.Consumer

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet.FirstInk

theorem shoal_case : ShoalCase := by
  intro g j _ e r pay
  exact Shoal.forbid (Shoal.thin_at r) pay

theorem origin_of_shoal_rest
    (clock : ∀ g (j : MachineStage g), j.startBirth → Twenty.Clock j.r j.h j.c j.M)
    (finish : ∀ g (j : MachineStage g) (init : j.startBirth), Harbor.installed j init)
    (rest : ShoalRest) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.New, Newborn.originAt j e :=
  use_shoal shoal_case clock finish rest

end Gacs.Paper.Frontier.Cradle.Glass
