module

public import Crest23.Pin

/-! §20.3. A dry permission has an earlier observable home. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Gap15 Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section

variable {g : Goal}

/-- Survey the entire earlier part at the sender of an actual permission.
The linked capture additionally uses the displayed budget on the dry start. -/
def Survey (j : MachineStage g) (e : j.New) : Prop :=
  ∀ (D : Bool) (x X : ℤ) (b d T : Time),
    let o := Ten.shift e.x (!D) j.s.next.B
    T ≤ e.v → belonging j.A o x T → (j.data x T).core.val.growing D = true →
    j.clearBand o d T → d+10*j.s.high+12000000000*halfRead j.s ≤ T →
    LastOwner (g:=g) j o X b T →
    b+12000000000*halfRead j.s < T ∧
    (∀ r, d+10*j.s.high+1202*halfRead j.s ≤ r → b+1202*halfRead j.s ≤ r →
      r+11000000000*halfRead j.s ≤ T →
      ∃ h ∈ Set.Icc r (r+12000000000000*j.s.high), candidate j.r j.h o h ∧
        ∀ v ∈ Set.Icc (h-900000000000*j.s.high) h, cohort j.r j.h o v) ∧
    (d+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s →
      ∀ E, E+11000000000*halfRead j.s = T →
        ∃ c, d+3*j.s.high ≤ c ∧ c < E ∧ T ≤ c+j.s.next.high ∧
          captures j.r j.h o c ∧ linkedDates j.r j.h o c E)

def SurveyCase : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e → Survey j e

def SurveyRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → Newborn.originAt j e

theorem restore_survey (paid : SurveyCase) (rest : SurveyRest) : OwnerRest := by
  intro g j init seen e unlinked other young
  exact rest g j init seen e unlinked other young (paid g j init seen e unlinked other young)

end
end Gacs.Paper.Frontier.Cradle.Glass
