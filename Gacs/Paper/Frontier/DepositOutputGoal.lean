module

public import Gacs.Paper.Frontier.DepositHeld
public import Gacs.Paper.Frontier.ShelterPulse
public import Gacs.Paper.Frontier.ShelterSixProcess

/-! §19.11 and §20.2. Discharge the continuing output on the actual
terminal reading. Even three different Rand decisions suffice when
all three Process passes are undamaged. When one is hit, correct
the two surviving passes from their physical input words. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Parity Live.Parity.Height
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.Task} {s : Level}

abbrev picked (g : Goal) := Ribbon.receiver305 g

def output (e : j.Task) (w : Slice) (b : Bool) : j.U.S :=
  (b,j.U.Tr (arg g e w))

def liveBank (a : Six.Schedule (completed e).window) (k : Fin 3) :=
  ¬risk (completed e).window (a.pa k) (a.pb k)

def OutputGoal : Prop :=
  ∀ g {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    j.startBirth → ∀ (w : Slice) (h : Six.Schedule (completed e).window)
      (X : Fin 3 → Parity.Trace) (coin : Bool) (date snap : Time) (scar : Fin 2 → ℕ),
    (∀ b, output e w b ∉ j.U.L.bad) →
    Nineteen.last j.r j.h e.x date e.v →
    (∀ k, liveBank h k → Six.readJob j.s (X k)) →
    ((∃ k, ¬liveBank h k) → ∀ k, liveBank h k →
      apart 4 (Six.saved j.s (picked g).degree (X k 0)) (Six.coded (picked g).scale coin)) →
    (∀ i, Twenty.outside scar i.val →
      rail (picked g) j e.x snap markedSlot i =
        (packet (picked g) j).code.encode (body (picked g) j (output e w false)) i) →
    (∀ k, liveBank h k → ∀ i, Twenty.outside scar i.val →
      rail (picked g) j e.x snap (Slot.vote k.val) i =
        (packet (picked g) j).code.encode (pulse (picked g) j (output e w (Six.bit j.s (X k)))) i) →
    (∀ i, Twenty.outside scar i.val → ∀ b,
      rail (picked g) j e.x date Slot.util i b =
        (rail (picked g) j e.x snap markedSlot i b ^^
          Gacs.Paper.majority (fun k : Fin 3 => rail (picked g) j e.x snap (Slot.vote k.val) i b))) →
    Twenty.finish j.r j.h e.x e.a e.v (projected g e w)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit

