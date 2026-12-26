module

public import Basin23.Pin
public import Passage22.Drift

/-! §20.3. Preserve the quarter and the selected physical signal. The
far case must now exhibit a young launch with a long remaining interval.
The mismatch case is carried through without modification. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

namespace Deep
open Soundings

def Long (r : Row j e) :=
  Basin.Seeded r ∧ ∃ a, r.z+10000000000000*halfRead j.s ≤ a ∧
    a ≤ r.z+40000000000000000000*halfRead j.s ∧ a ≤ r.T ∧
    Thrust.launchRow j r.o a ∧ Thrust.hot j r.o a ∧
    (∀ k < j.s.Q, (stateRow j.r j.h r.o a k).age.val ≤ 20000000000000000000000000000*j.s.Q) ∧
    a+1000000000000000000000000000000000000*halfRead j.s < r.T

def OpenRow (j : MachineStage g) (init : j.startBirth) (e : j.New) :=
  ∃ r : Row j e, ¬Shoal.Removed r ∧ Basin.Hot r ∧ Basin.Quarter r ∧
    ((Basin.Far r init ∧ Long r) ∨ Basin.Clash r init)

end Deep

def DeepRest : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth), MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → OldStrike j e → Shoal.OpenRow j init e →
      Basin.OpenRow j init e → Deep.OpenRow j init e → Newborn.originAt j e

def DeepCase : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth),
    Twenty.Clock j.r j.h j.c j.M → Harbor.installed j init →
    ∀ (e : j.New), Survey j e → ∀ r : Soundings.Row j e, Basin.Quarter r →
      Basin.Far r init → Newborn.originAt j e ∨ Deep.Long r

theorem restore_deep (paid : DeepCase)
    (clock : ∀ g (j : MachineStage g), j.startBirth → Twenty.Clock j.r j.h j.c j.M)
    (finish : ∀ g (j : MachineStage g) (init : j.startBirth), Harbor.installed j init)
    (rest : DeepRest) : BasinRest := by
  intro g j init seen e unlinked other short survey wet old row current
  have applyRest := rest g j init seen e unlinked other short survey wet old row current
  obtain ⟨r,keep,hot,quarter,far|clash⟩ := current
  · rcases paid g j init (clock g j init) (finish g j init) e survey r quarter far with done|long
    · exact done
    exact applyRest ⟨r,keep,hot,quarter,.inl ⟨far,long⟩⟩
  exact applyRest ⟨r,keep,hot,quarter,.inr clash⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
