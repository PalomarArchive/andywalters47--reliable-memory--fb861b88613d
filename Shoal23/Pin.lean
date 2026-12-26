module

public import Soundings23.Pin

/-! §20.3. Restrict the existing physical alternatives at the same struck
sender. The entry observation is on the two dwells ending 20H before z. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

namespace Turn
def splitAt {s : Level} (l k : ℕ) (x : Age s) : Prop := x.val ≤ l ∨ s.U ≤ x.val + k
end Turn

namespace Shoal
open Soundings

def Seed (r : Row j e) (a : Time) :=
  ∀ t y, a ≤ t+2*j.s.high → t ≤ a → belonging j.A r.o y t →
    Turn.splitAt (9000000000000000000000000000*j.s.Q) (10000000000*j.s.Q)
      (j.data y t).core.val.age

def Removed (r : Row j e) :=
  r.T ≤ r.z+1000000000000000000000000000*halfRead j.s ∧
  (j.data r.y r.T).core.val.age.val ≤ Gap15.stopAt j.s ∧
  (¬Prior r ∨ ∃ a, a+20*j.s.high = r.z ∧ Seed r a)

def OpenRow (j : MachineStage g) (init : j.startBirth) (e : j.New) :=
  ∃ r : Row j e, (¬Prior r ∨ (Prior r ∧ ∃ p : Slot r init,
    p.s.summit < r.z+2000*halfRead j.s ∨ Mismatch r p)) ∧ ¬Removed r
end Shoal

def ShoalRest : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth), MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → OldStrike j e → Shoal.OpenRow j init e →
      Newborn.originAt j e

def ShoalCase : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → ∀ (e : j.New) (r : Soundings.Row j e),
    Shoal.Removed r → False

theorem restore_shoal (paid : ShoalCase) (rest : ShoalRest) : SoundingRest := by
  intro g j init seen e unlinked other short survey wet old ex
  obtain ⟨r,which⟩ := ex
  exact rest g j init seen e unlinked other short survey wet old ⟨r,which,paid g j init e r⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
