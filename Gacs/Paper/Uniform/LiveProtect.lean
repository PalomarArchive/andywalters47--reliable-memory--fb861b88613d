module

public import Gacs.Paper.Uniform.LiveFence
public import Gacs.Paper.Uniform.LiveMask
public import Gacs.Paper.Uniform.LivePorts

/-! §§19.7, 19.11 and 19.12. Scalar command and pulse transport.
The same three paid codec windows are used. Payload jobs remain broad. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Protection
open Twelve
def startArgs (u : Visit) := u.gap + u.s.Q
def afterRead (u : Visit) :=
  startArgs u + 4*u.code + (60*u.s.Q + 2*u.code) + u.drawers + (20*u.s.Q + 2*u.code)
def copyPair : Orders :=
  (({} : Orders).pair Slot.buffer none drawSlot).pair markedSlot none Slot.hold

def combineOne (o : Orders) (r : ℕ) : Orders :=
  let put (v : Orders) (b : Bool) := v.act (Slot.box (Slot.check r) b)
    (.xor (none,Slot.box markedSlot b) (none,Slot.box (Slot.vote r) b))
  put (put o false) true

def tally : Orders := combineOne (combineOne (combineOne {} 0) 1) 2

def install : Orders :=
  let back (o : Orders) (r : ℕ) := o.pair (Slot.vote r) none (Slot.check r)
  back (back (back {} 0) 1) 2

def readStart (w : Visit) := startArgs w + 3*w.code
def gateStart (w : Visit) := readStart w + w.code
def passWire (last : ℕ) (codec : Need → Rows) (w : Visit) (r t : ℕ) : Orders :=
  if t < w.gap then {}
  else if t < startArgs w then copyPair
  else if t < readStart w then {}
  else if t < gateStart w then
    (codec ⟨w.s,w.addr,t-readStart w,.complement,true,whole Slot.buffer,whole resultSlot⟩).narrow
  else if t < afterRead w then
    if w.addr.toNat = last then {}
    else ({} : Orders).constant resultSlot false
  else
    (codec ⟨w.s,w.addr,t-afterRead w,.complement,false,whole resultSlot,whole (Slot.vote r)⟩).narrow

def begin (w : Visit) := w.s.process + w.refreshCost
def cut (w : Visit) := 3*w.passCost + w.gap
def endAt (w : Visit) := begin w + cut w

def pass (last : ℕ) (codec : Need → Rows) (w : Visit) := passWire last codec w

def branch (last : ℕ) (codec : Need → Rows) (w : Visit) (t : ℕ) : Orders :=
  if t < 3*w.passCost then pass last codec w (t/w.passCost) (t%w.passCost)
  else if t + 2*w.s.Q < cut w then {}
  else if t + w.s.Q < cut w then tally
  else install

def route (last : ℕ) (codec : Need → Rows) (w : Visit) (x : Face) (_word : ℕ) (fallback : Orders) :=
  if x.member && decide (begin w ≤ x.age ∧ x.age < endAt w)
    then branch last codec w (x.age-begin w)
    else fallback

end Gacs.Paper.Uniform.Live.Protection
