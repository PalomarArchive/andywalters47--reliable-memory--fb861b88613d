module

public import Inlet23.Pin

/-! §20.3. The same hot sender must admit a mismatched protected read. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

namespace Sound
open Soundings

def OpenRow (j : MachineStage g) (init : j.startBirth) (e : j.New) :=
  ∃ r : Row j e, ¬Shoal.Removed r ∧ Basin.Hot r ∧ Basin.Quarter r ∧
    ∃ p : Slot r init, Mismatch r p

end Sound

def SoundRest : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth), MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → OldStrike j e → Shoal.OpenRow j init e →
      Basin.OpenRow j init e → Deep.OpenRow j init e →
      Inlet.OpenRow j init e → Sound.OpenRow j init e → Newborn.originAt j e


open Soundings

def SoundCase : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth), Twenty.Clock j.r j.h j.c j.M →
    Harbor.installed j init → ∀ (e : j.New) (r : Row j e), Deep.Long r →
      Prior r ∨ recentRead r → Newborn.originAt j e ∨ ∃ p : Slot r init, Mismatch r p

theorem restore_sound (paid : SoundCase)
    (clock : ∀ g (j : MachineStage g), j.startBirth → Twenty.Clock j.r j.h j.c j.M)
    (finish : ∀ g (j : MachineStage g) (init : j.startBirth), Harbor.installed j init)
    (rest : SoundRest) : InletRest := by
  intro g j init seen e unlinked other short survey wet old row current deep inlet
  have useRest := rest g j init seen e unlinked other short survey wet old row current deep inlet
  obtain ⟨r,keep,hot,quarter,far|clash⟩ := inlet
  · rcases paid g j init (clock g j init) (finish g j init) e r far.2.1 far.2.2 with done|miss
    · exact done
    exact useRest ⟨r,keep,hot,quarter,miss⟩
  exact useRest ⟨r,keep,hot,quarter,clash.2.2⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
