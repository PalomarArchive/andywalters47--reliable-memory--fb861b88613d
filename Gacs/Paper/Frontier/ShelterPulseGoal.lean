module

public import Gacs.Paper.Frontier.ShelterSixSnap
public import Gacs.Paper.Frontier.RecoverHardware
public import Gacs.Paper.Frontier.RecoverReload

/-! Algorithm 19.11. Use the actual §19.1 raw and validity jobs at
the final control coordinate only. A damaged staging run may leave an
arbitrary word. A later island may change the words, within distance. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Six
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height Live.Recover
open scoped Classical
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 1100000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
  {s : Level} {r : ℕ}

def lastPin (s : Level) : Fin (Recover.panel s Access.fixed) :=
  Fin.natAdd (Binary.width s.next+(Ribbon.Solo s).utility) 0

def saved (s : Level) (r : ℕ) (x : Plane) :=
  Ribbon.wordAt (checks s) (degree s r) Slot.buffer x

def impulse (s : Level) (r : ℕ) (b : Bool) : Ribbon.ScalarData s r :=
  Ribbon.pins fun i => if i.val = (lastPin s).val then b else false

def coded (ok : Scale s.plan r) (b : Bool) :=
  (RS.binaryCode (n:=checks s) (t:=4) (degree s r) (header_room s ok)).encode
    (Recover.single (impulse s r b))

def readJob (s : Level) (x : Parity.Trace) :=
  Plays (carrierWidth s) x 0 (Ribbon.duration s (Recover.panel s Access.fixed))
    (Ribbon.decoder s (Recover.panel s Access.fixed) Slot.buffer (Recover.Receiver.out resultSlot))

def bit (s : Level) (x : Parity.Trace) :=
  x (Ribbon.duration s (Recover.panel s Access.fixed)) (lastPin s).val (Live.low resultSlot)

def PulseGoal : Prop :=
  ∀ {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    (h : Schedule e) {r : ℕ} (ok : Scale j.s.plan r) (_fits : Ribbon.Room j.s r)
    (X : Fin 3 → Parity.Trace) (coin : Bool),
    let dry := fun k => ¬ risk e (h.pa k) (h.pb k)
    (∀ k, dry k → readJob j.s (X k)) →
    (risk e (h.ca 2) (h.cb 2) → ∀ k, saved j.s r (X k 0) = saved j.s r (X 0 0)) →
    (¬risk e (h.ca 2) (h.cb 2) → ∀ k, dry k →
      apart 4 (saved j.s r (X k 0)) (coded ok coin)) →
    ∃ b, (¬risk e (h.ca 2) (h.cb 2) → b = coin) ∧ ∀ k, dry k → bit j.s (X k) = b

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Six
