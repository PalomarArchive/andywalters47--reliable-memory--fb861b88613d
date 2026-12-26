module

public import Tide23.Pin
public import Gacs.Paper.Frontier.DuetLatestGoal

/-! §20.3. Keep the same isolation or creator demand on a true birth,
now restricted to histories with a last owner in the stated time window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section

def ShortOwner {g : Goal} (j : MachineStage g) (e : j.New) : Prop :=
  ∃ x b, LastOwner (g:=g) j e.x x b e.v ∧ e.v ≤ b+9000000*halfRead j.s

def OwnerCase : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e

def OwnerRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e → Newborn.originAt j e

theorem restore_short_owner (paid : OwnerCase) (rest : OwnerRest) : GermRest := by
  intro g j init seen e unlinked other
  exact rest g j init seen e unlinked other (paid g j init seen e unlinked other)

end
end Gacs.Paper.Frontier.Cradle.Glass
