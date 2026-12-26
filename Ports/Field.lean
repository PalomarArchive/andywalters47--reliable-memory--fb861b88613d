module

public import Ports.Result
public import Ports.Word

/-! CLAUDE_1, 24 December 2026. §§8, 18-20. **The field `portsIsland`, reduced to the relay**: the mail delivers what the
neighbours' lanes hold (`Relay`). The statement is the one of `Leaves`, with the early reads `seen` added; both
places which use the field have them. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Ballot Stage.Pending Shelter
open Cradle.Glass
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000

/-- Every struck task gets one accepted group of samples from the relay. -/
def Relay (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) : Prop :=
  ∀ (e : j.Task) (init : j.startBirth), Twenty.guarded j.r j.h e.x e.a true → Gated.Near e →
    (∃ t, smudge j.s j.L j.h e.x e.a t) →
      ∃ z lo hi lost, Relayed e (itinerary e GTargets.relight_bound init) z lo hi lost

/-- **The field from the relay.** -/
theorem ports_island (relay : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth → Relay g j) :
    ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task) (_wet : e.Struck) (init : j.startBirth),
      MailTime.seen g j →
      let w := WorkBand.Cycle.Shelter.select e GTargets.relight_bound init
        (WorkBand.Cycle.Shelter.canonical e GTargets.relight_bound init)
      Twenty.guarded j.r j.h e.x e.a true → Gated.Near e → WorkBand.Cycle.Shelter.door g e w := by
  intro g j e wet init seen w wide near
  obtain ⟨v₀,y,hit⟩ := wet.hit.1
  obtain ⟨z,lo,hi,lost,R⟩ := relay g j init e init wide near ⟨v₀,y,hit⟩
  exact door_of_relay (Thrust.first_word init seen) init GTargets.relight_bound _ wide near hit R

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
