module

public import Estuary23.Ordinary
public import Estuary23.Signal
public import Harbor23.Result
public import Survey23.Result
public import Crest23.Result
public import Tide23.Result
public import Lane22.Result
public import Centre22.Result
public import Band21.Result
public import Spent21.Result
public import Return21.Result
public import Cover21.Result
public import Renewal21.Result
public import Dry21.Result

/-! Supply the same paid vote to the sender proof at the actual decoded birth.
Neither helper uses the Frontier record or imports its consumer. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2600000

theorem installed_seal : RestrictedLateRest :=
  (restore_restricted
    (restore_renewal
    (restore_cover
    (restore_return
    (restore_spent
    (restore_band
    (restore_loss
    (restore_exit
    (restore_barrier
    (restore_reset
    (restore_post
    (restore_recent
    (restore_cone
    (restore_blank
    (restore_native
    (restore_shoulder
    (restore_phase
    (restore_twin
    (restore_wake
    (restore_pace
    (restore_break
    (restore_spring
    (restore_debit
    (restore_recall
    (restore_dawn
    (restore_span
    (restore_onset
    (restore_delay
    (restore_reach
    (restore_cross
    (restore_passage
    (restore_blackout
    (restore_provenance
    (restore_mass centre_result))))))))))))))))))))))))))))))))))

theorem seal_at (g : Goal) (j : MachineStage g)
    (init : j.startBirth) (seen : MailTime.seen g j) (e : j.New) :
    sealedRead (g:=g) j e :=
  read_receipt installed_seal g j init seen e

theorem strike_case : StrikeCase := by
  intro g j init seen clock installed e _ other short survey _
  exact resolve_gap init clock installed other short survey (seal_at g j init seen e)

theorem origin_of_strike_rest
    (clock : ∀ g (j : MachineStage g), j.startBirth → Twenty.Clock j.r j.h j.c j.M)
    (finish : ∀ g (j : MachineStage g) (init : j.startBirth), Harbor.installed j init)
    (rest : StrikeRest) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.New, Newborn.originAt j e :=
  origin_of_wet_rest (restore_strike strike_case clock finish rest)

end
end Gacs.Paper.Frontier.Cradle.Glass
