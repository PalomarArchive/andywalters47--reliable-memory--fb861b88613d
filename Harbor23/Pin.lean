module

public import Survey23.Pin

/-! §20.3. The dry child and both possible senders. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section

/-- The 3H tested by clearBand ends at the wide guard's true endpoint. -/
def DryBirth {g : Goal} (j : MachineStage g) (e : j.New) : Prop :=
  j.clearBand e.x e.a e.v ∧
  ∀ r, j.clearBand (Ten.shift e.x r j.s.next.B) e.a (e.a+3*j.s.next.high-3*j.s.high)

def DryCase : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → DryBirth j e → Newborn.originAt j e

def WetRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → Newborn.originAt j e

theorem restore_dry_birth (paid : DryCase) (rest : WetRest) : SurveyRest := by
  intro g j init seen e unlinked other young survey
  by_cases dry : DryBirth j e
  · exact paid g j init seen e unlinked other young survey dry
  exact rest g j init seen e unlinked other young survey dry

end
end Gacs.Paper.Frontier.Cradle.Glass
