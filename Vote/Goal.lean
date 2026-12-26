module

public import Gacs.Paper.Frontier.BankApplied
public import Gacs.Paper.Frontier.DepositOutput
public import Gacs.Paper.Frontier.ShelterSelect

/-! CLAUDE_1, 22 December 2026. The lab's ChargeGoal (#4685) with a general recovery window in place
of a task, and with the input of the computation as a free argument. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Desk Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}

abbrev Plan (e : j.RecoveryWindow) := Six.Schedule e

def output (z₀ : Ten.Input j.U.S) (b : Bool) : j.U.S := (b,j.U.Tr z₀)

def liveBank {e : j.RecoveryWindow} (a : Plan e) (k : Fin 3) := ¬risk e (a.pa k) (a.pb k)

/-- Only the physical Cpt bits used to prepare this header and gather
its upper command bit. The low bit of a live command is unrestricted. -/
structure Terminal (e : j.RecoveryWindow) (z₀ : Ten.Input j.U.S) (r : Fin 3) (a b : Time) : Prop where
  data : ∀ i < Banks.stem j.s, ∀ u ∈ Set.Icc a b,
    heightAt j e.y i u + 1 = Banks.openAt j.s r + 2*j.s.Q →
    Caller.Field.terminal (picked g).frame j.n (j.h (point j e.y (i+1)) u) =
      Banks.bodyBit (picked g) j z₀ i
  live : ∀ u ∈ Set.Icc a b,
    Banks.openAt j.s r ≤ heightAt j e.y (Wave.mouth j.s+1) u →
    heightAt j e.y (Wave.mouth j.s+1) u < Banks.openAt j.s r + 4*j.s.Q + 2*Wave.mouth j.s →
    Caller.Field.terminal (picked g).frame j.n
      (j.h (point j e.y (Wave.mouth j.s+1)) u) = true

/-- Outside one pass, the two others are undamaged flights of this schedule and end with the same
computed data and the same live command. The neighbours they saw are not mentioned. -/
def Twin (h : Plan e) (z₀ : Ten.Input j.U.S) (m : Fin 3) : Prop :=
  ∀ r, r ≠ m → ¬risk e (h.ca r) (h.cb r) ∧ Terminal e z₀ r (h.ca r) (h.cb r) ∧
    ∃ f : Flight j e.y e.a e.u e.v r, f.i = h.pivot ∧ f.a = h.ca r ∧ f.b = h.cb r

def trace (h : Plan e) (k : Fin 3) : Parity.Trace :=
  Banks.series (picked g) j e.y (h.pa k) (h.pb k) (Banks.lit j.s k)

def coin (h : Plan e) : Bool := Banks.draw (picked g) j e.y (h.ca 2) (h.cb 2)

structure Reading (h : Plan e) (snap : Time) : Prop where
  moment : ∃ m, Gate e h.pivot h.summit m snap
  dry : ¬risk e snap snap
  membersAt : members j.r j.h e.y snap
  past : h.pb 2 < snap
  age : ∀ i < j.s.Q, Six.untilEnd j.s 2 < heightAt j e.y i snap ∧
      heightAt j e.y i snap ≤ Six.untilEnd j.s 2 + 61*j.s.Q

structure Four (h : Plan e) (z₀ : Ten.Input j.U.S) (snap : Time) (scar : Fin 2 → ℕ) : Prop where
  seen : Reading h snap
  order : ∀ p : Banks.Place j.s, Twenty.outside scar p.val →
    ∀ d : Banks.Digit j.s (picked g).degree, ∀ t ∈ Set.Ico snap h.summit,
      Crossing.tag false (Crossing.memory (picked g) j e.y (Banks.column p d) t).votes.order
  paid : ∀ k, liveBank h k → Six.readJob j.s (trace h k)
  correct : (∃ k, ¬liveBank h k) → ∀ k, liveBank h k →
      apart 4 (Six.saved j.s (picked g).degree (trace h k 0)) (Six.coded (picked g).scale (coin h))
  kept : ∀ i, Twenty.outside scar i.val →
      rail (picked g) j e.y snap markedSlot i =
        (packet (picked g) j).code.encode (body (picked g) j (output z₀ false)) i
  right : ∀ k, liveBank h k → ∀ i, Twenty.outside scar i.val →
      rail (picked g) j e.y snap (Slot.vote k.val) i =
        (packet (picked g) j).code.encode (pulse (picked g) j (output z₀ (Six.bit j.s (trace h k)))) i

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
