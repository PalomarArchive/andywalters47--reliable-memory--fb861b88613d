module

public import Gacs.Paper.Uniform.LiveWork

/-! I → F. The base memory theorem uses identity Pl-trans.
We still schedule all three old packets, both shifts, actual
boundary displays and the full span of identity iterations
for every Update. Decode and Encode remain explicit requests. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Visit
open Twelve Twenty

variable (v : Visit)

/-- Unpack one staged packet and re-encode it. On the update
branch decode all three immutable arguments first. -/
def runSlice (update : Bool) :=
  v.gap + (if update then 8*v.code + span v.s else 4*v.code)

def slice (update : Bool) (r t : ℕ) : Task :=
  if t < v.gap then blank else
  let j := t-v.gap
  if update then
    if j < 6*v.code then
      let p := j/(2*v.code)
      let atStart := p*span v.s
      v.payload true (.bank (Slot.toUpdate p) atStart) (.bank (Slot.plUpdate p) atStart)
        (j%(2*v.code))
    else if j < 6*v.code + span v.s then
      blank -- Pl-trans^S is identity at each old position.
    else
      -- Keep the checked dispersion at the center window through
      -- the vote. A local systematic gate does not translate columns.
      v.payload false (.bank (Slot.plUpdate 1) (span v.s)) (.bank (Slot.check r) (span v.s))
        (j-6*v.code-span v.s)
  else if j < 2*v.code then
    v.payload true (whole Slot.refresh) (whole Slot.decoded) j
  else v.payload false (whole Slot.decoded) (whole (Slot.check r)) (j-2*v.code)

/-- Refresh includes unload, three protected passes, one
local vote and reload. Update reserves both shifts. -/
def cycle (update : Bool) :=
  60*v.s.Q + 3*v.runSlice update + v.s.Q + 60*v.s.Q +
    (if update then 80*v.s.Q else 0)

def putFirst (t : ℕ) : Task :=
  if t < 40*v.s.Q then
    copy (transferPair v.s (Slot.received false) (Slot.toUpdate 0) 0 0 (span v.s) t)
  else copy (spread v.s 0 (Slot.toUpdate 1) (span v.s) (t-40*v.s.Q) false)

def nextSlice (i t : ℕ) : Task :=
  if i+1 < v.s.next.P then
    copy (spread v.s (i+1) (Slot.toUpdate 2) (2*span v.s) t false)
  else if t < 40*v.s.Q then
    copy (transferPair v.s (Slot.received true) (Slot.toUpdate 2) 0 (2*span v.s) (span v.s) t)
  else blank

def slide (i t : ℕ) : Task :=
  if v.s.next.P ≤ i+1 then blank else
  let p := t/(40*v.s.Q)
  copy (transferPair v.s (Slot.toUpdate (p+1)) (Slot.toUpdate p) ((p+1)*span v.s)
    (p*span v.s) (span v.s) (t%(40*v.s.Q)))

def onePacket (update : Bool) (i age : ℕ) : Task :=
  let target := if update then Slot.updated else Slot.refresh
  if age < 60*v.s.Q then
    if update then v.nextSlice i age else copy (spread v.s i Slot.refresh 0 age false)
  else
    let t := age-60*v.s.Q
    let w := v.runSlice update
    if t < 3*w then v.slice update (t/w) (t%w)
    else if t < 3*w+v.s.Q then tally target (Slot.check 0)
    else if t < 3*w+61*v.s.Q then
      copy (spread v.s i target (if update then span v.s else 0) (t-3*w-v.s.Q) true)
    else if update then v.slide i (t-3*w-61*v.s.Q)
    else blank

/-- A single fixed budget covers both choices, so a local
command error cannot shift the next phase's clock. -/
def refreshCost := 100*v.s.Q + v.s.next.P * v.cycle true

def repair (update : Bool) (age : ℕ) : Task :=
  if age < 100*v.s.Q then
    if update then v.putFirst age else blank
  else
    let t := age-100*v.s.Q
    let i := t / v.cycle true
    let j := t % v.cycle true
    if v.s.next.P ≤ i ∨ v.cycle update ≤ j then blank else v.onePacket update i j

/-- A vacancy command erases old packet indices one by one
from the local bank, not via an unbounded-width scalar write.
Hold is not touched: at this point it already has the code of the new vacant letter
without its coin, which is the vacancy itself (§20.2). -/
def wipe (age : ℕ) : Task :=
  let i := age / v.s.Q
  if i == 0 then
    assign fun o => (o.constant Slot.buffer false).constant Slot.redun false
  else if i ≤ v.s.P then assign fun o => {o with get := some (i-1,low Slot.buffer)}
  else blank

/-- The simpler germ action, Algorithm 19.13. The original
payload has no checks yet. Its new opposite-half checks and
the address-zero color still need their literal encoders. -/
def lift (age : ℕ) : Task :=
  let cycle := 120*v.s.Q + 2*v.code
  let i := age / cycle
  let t := age % cycle
  if i < v.s.next.P then
    if t < 60*v.s.Q then copy (spread v.s i Slot.decoded 0 t false true)
    else if t < 60*v.s.Q + 2*v.code then
      v.payload false (whole Slot.decoded) (whole Slot.updated) (t-60*v.s.Q)
    else copy (spread v.s i Slot.updated 0 (t-60*v.s.Q-2*v.code) true)
  else if i == v.s.next.P && decide (t < v.code) then
    v.work .color false .color (whole Slot.util) t
  else blank

end Gacs.Paper.Uniform.Live.Visit
