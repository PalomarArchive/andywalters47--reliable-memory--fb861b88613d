module

public import Gacs.Paper.Uniform.LiveIssued
public import Gacs.Paper.Uniform.LiveInstall
public import Gacs.Paper.Uniform.LiveDirectory

/-! §19.7 Randomize. Supply the single first-cell draw to the
systematic Rand position. Preserve a relay in the existing scratch
bank, separately from the zeroes of the code elsewhere. Only
adjacent reads and the old address are used. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section


def relay := 2*Slot.work 13
def randOut := 2*drawSlot

def forward (j : ℕ) : Act :=
  if j = 0 then .copy (none,Ribbon.rand) else .copy (some false,relay)

def broadcast (a : Need) : Orders :=
  let x := forward a.addr.toNat
  let y := if a.addr.toNat = Desk.stem Access.fixed a.level then x else .fill false
  (({} : Orders).act relay x).act randOut y

variable {m : ℕ} {w : Sample → Need}

def location (d : Demand m 144 w) : Form m 63 (fun t => (w t).addr.toNat) :=
  (Access.ordinal m).change (by intro x _;rw [d.sameAddr];rfl)

def hop (d : Demand m 144 w) : Operation m 69 (fun t => forward (w t).addr.toNat) :=
  Operation.choose ((location d).eq (Form.const 0))
    (Operation.fixed (.copy (none,Ribbon.rand))) (Operation.fixed (.copy (some false,relay)))

def fan (d : Demand m 144 w) : Wiring m 77 (fun t => broadcast (w t)) :=
  let place : Form m 63 (fun t => Desk.stem Access.fixed (w t).level) :=
    (Desk.beginWord m Access.fixed).widen.change (by intro t _;rw [d.sameLevel])
  let selected := (location d).eq place
  let emit := Operation.choose (selected.widen (e:=69)) (hop d) (Operation.fixed (.fill false))
  let feed := Wiring.write (d:=64) Wiring.clear (Form.const relay) (hop d)
  Wiring.write (d:=70) feed.widen (Form.const randOut) emit.widen


end
end Gacs.Paper.Uniform.Live.Systematic
