module

public import Gacs.Paper.Frontier.BirthShape
public import Gacs.Paper.Uniform.LiveRecoverInput
public import Gacs.Paper.Uniform.LiveRecoverMend
public import Gacs.Paper.Uniform.LiveDemand

/-! §19.1. The proposed isolated scalar read branch uses only the existing scope, clock and slot fields. It schedules one useful pulse in every group of three, ignores the flanks, and stops before either physical edge. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover
open Gacs.Strong (Word)
open Twelve RS
open Gacs.Paper.Uniform Live
section
set_option synthInstance.maxSize 1024

namespace Receiver
open Parity Parity.Height
def limit (s : Level) (H : ℕ) := Tree.decodeTime (checks s) (54*s.P) + Test.bill H
def out (b : ℕ) : Test.Point.Addr := ⟨Live.low b % Slot.boxes,Nat.mod_lt _ (by decide)⟩

def coldAt (q : Level) := Frontier.Upper.readBit (Frontier.Binary.code (Control.blankData q))
def asleepAt (q : Level) := Frontier.Upper.readBit (Frontier.Binary.code (Control.Natal.print q false))

def orders (s : Level) (H l : ℕ) (d : Test.Point.Addr) : Job :=
  thenJob (Tree.decodeTime (checks s) (54*s.P)) (Tree.rawJob (54*s.P) (checks s) l)
    (Test.finalize s.next H d (coldAt s.next) (asleepAt s.next))

def gated (s : Level) (H l : ℕ) (d : Test.Point.Addr) : Job :=
  fun z i => if i < carrierWidth s then orders s H l d z i else {}

def atAge (s : Level) (H l : ℕ) (d : Test.Point.Addr) (t i : ℕ) : Orders :=
  let z := t-2*s.Q
  if z%3=1 ∧ z/3 < limit s H then gated s H l d (z/3) i else {}

def pending (u : Need) :=
  u.scope.number = 0 ∧ u.decode = true ∧ u.input.slot < 30 ∧ u.output.slot < 30

def clocked (H : ℕ) (u : Need) :=
  atAge u.level H u.input.slot (out u.output.slot) u.age u.addr.toNat

noncomputable def launch (u : Need) := clocked (panel u.level Access.fixed) u
end Receiver

end
end Gacs.Paper.Uniform.Live.Recover

