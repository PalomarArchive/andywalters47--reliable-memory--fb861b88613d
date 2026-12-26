module

public import Shoal23.Pin
public import Estuary23.WindowPocket23

/-! §20.3. Both remaining alternatives use the same struck sender,
quarter witness and actual high-age member selected by the price. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

namespace Basin
open Soundings

def Seed (r : Row j e) (a : Time) :=
  ∀ t y, a ≤ t+2*j.s.high → t ≤ a → belonging j.A r.o y t →
    Turn.splitAt (9000000000000000000000000000*j.s.Q) (7000*j.s.Q)
      (j.data y t).core.val.age

def Seeded (r : Row j e) := ∃ a, a+20*j.s.high = r.z ∧ Seed r a

def Quarter (r : Row j e) :=
  ∃ i : ℕ, (i = j.s.Q/4 ∨ i = 3*(j.s.Q/4)) ∧
    (∀ h, Tide.pocketAt j.s e.x i h → Quiet j.s j.L j.h h (e.a+10*j.s.high) e.v) ∧
    25*|Nineteen.place j.s e.x r.k-Nineteen.place j.s e.x i| ≤ (j.s.next.B:ℤ)

def Hot (r : Row j e) :=
  j.s.process+1000000000000000*j.s.Q < (j.data r.y r.T).core.val.age.val

def Far (r : Row j e) (init : j.startBirth) :=
  r.z+1000000000000*halfRead j.s ≤ r.T ∧ (¬Prior r ∨ Seeded r) ∧
  (¬Prior r ∨ (Prior r ∧ ∃ p : Slot r init,
    p.s.summit < r.z+2000*halfRead j.s ∨ Mismatch r p))

def Clash (r : Row j e) (init : j.startBirth) :=
  Prior r ∧ ¬Seeded r ∧ ∃ p : Slot r init, Mismatch r p

def OpenRow (j : MachineStage g) (init : j.startBirth) (e : j.New) :=
  ∃ r : Row j e, ¬Shoal.Removed r ∧ Hot r ∧ Quarter r ∧ (Far r init ∨ Clash r init)

end Basin

def BasinRest : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth), MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → OldStrike j e → Shoal.OpenRow j init e →
      Basin.OpenRow j init e → Newborn.originAt j e

def BasinCase : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth), MailTime.seen g j →
    Twenty.Clock j.r j.h j.c j.M → Harbor.installed j init →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → OldStrike j e → Shoal.OpenRow j init e →
      Newborn.originAt j e ∨ Basin.OpenRow j init e

theorem restore_basin (paid : BasinCase)
    (clock : ∀ g (j : MachineStage g), j.startBirth → Twenty.Clock j.r j.h j.c j.M)
    (finish : ∀ g (j : MachineStage g) (init : j.startBirth), Harbor.installed j init)
    (rest : BasinRest) : ShoalRest := by
  intro g j init seen e unlinked other short survey wet old row
  rcases paid g j init seen (clock g j init) (finish g j init) e unlinked other short survey
      wet old row with done|rem
  · exact done
  exact rest g j init seen e unlinked other short survey wet old row rem

end
end Gacs.Paper.Frontier.Cradle.Glass
