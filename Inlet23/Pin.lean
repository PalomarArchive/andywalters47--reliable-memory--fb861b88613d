module

public import Deep23.Pin

/-! §20.3. A long launch on the same selected sender now requires either
a prior owner or a real recent capture. Preserve the mismatch unchanged. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

namespace Soundings

def recentRead (a : Row j e) := ∃ d, captures j.r j.h a.o d ∧
  3*j.s.high ≤ d ∧ d ≤ a.T ∧ a.z ≤ d+10000000000000000000000000000000000000*halfRead j.s

end Soundings

namespace Inlet
open Soundings

def OpenRow (j : MachineStage g) (init : j.startBirth) (e : j.New) :=
  ∃ r : Row j e, ¬Shoal.Removed r ∧ Basin.Hot r ∧ Basin.Quarter r ∧
    ((Basin.Far r init ∧ Deep.Long r ∧ (Prior r ∨ recentRead r)) ∨ Basin.Clash r init)

end Inlet

def InletRest : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth), MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → OldStrike j e → Shoal.OpenRow j init e →
      Basin.OpenRow j init e → Deep.OpenRow j init e →
      Inlet.OpenRow j init e → Newborn.originAt j e


def InletCase : Prop :=
  ∀ g (j : MachineStage g), j.startBirth →
    ∀ (e : j.New) (r : Soundings.Row j e), Deep.Long r → ¬Soundings.Prior r →
      Soundings.recentRead r

theorem restore_inlet (paid : InletCase) (rest : InletRest) : DeepRest := by
  intro g j init seen e unlinked other short survey wet old row current deep
  have applyRest := rest g j init seen e unlinked other short survey wet old row current deep
  obtain ⟨r,keep,hot,quarter,far|clash⟩ := deep
  · exact applyRest ⟨r,keep,hot,quarter,.inl ⟨far.1,far.2,
      or_iff_not_imp_left.mpr (paid g j init e r far.2)⟩⟩
  exact applyRest ⟨r,keep,hot,quarter,.inr clash⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
