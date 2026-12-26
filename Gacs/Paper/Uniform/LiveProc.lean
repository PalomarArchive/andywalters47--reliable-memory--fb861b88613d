module

public import Gacs.Paper.Uniform.LiveDrawer

/-! I → F. Algorithm 19.11 and encoded complement maintenance.
The local order is broadcast once. All three reads of logical
mail use the same immutable arguments. No decoded mailbox is
ever pasted over a subinterval of a protected codeword. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Twenty

def drawSlot := Slot.work 15
def markedSlot := Slot.work 14

/-- The random contribution is separately encoded from
one stored sample. Form the corrected complete codeword
in a different bank, so repeated writes are idempotent.
The codec must be zero-centered and linear on this input. -/
def overlay (o : Orders) : Orders :=
  let put (p : Orders) (h : Bool) :=
    p.act (Slot.box markedSlot h)
      (.xor (none,Slot.box Slot.hold h) (none,Slot.box drawSlot h))
  put (put o false) true

namespace Visit
variable (v : Visit) {n w : ℕ} (c : Command v.s n w)

def passCost := v.gap + 81*v.s.Q + 9*v.code + v.drawers

/-- One independent broad pass. Read voted scalar result
and three old protected arguments. The arbitrary cell's
first symbolic post is separately unpacked. -/
def pass (r t : ℕ) : Task :=
  if t < v.gap then blank
  else if t < v.gap+v.s.Q then assign overlay
  else
    let u := t-v.gap-v.s.Q
    if u < 4*v.code then
      let index := u/v.code
      let a := if index == 1 then Slot.util else Slot.retrieved (index == 2)
      if index == 3 then v.comp true markedSlot resultSlot (u%v.code)
      else v.comp true a (Slot.arg index) (u%v.code)
    else
      let x := u-4*v.code
      if x < 60*v.s.Q+2*v.code then v.stage c x
      else
        let y := x-60*v.s.Q-2*v.code
        if y < v.drawers then v.fillBank c y
        else
          let z := y-v.drawers
          if z < 20*v.s.Q+2*v.code then v.readBack c r z
          else v.comp false resultSlot (Slot.vote r) (z-20*v.s.Q-2*v.code)

/-- The two votes use disjoint banks. The payload vote
has no recipient if there is no second command. -/
def commit : Task := assign fun o =>
  let y := o.majority Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)
  if c.fromMail.isSome then y.majority Slot.updated (Slot.check 0) (Slot.check 1) (Slot.check 2)
  else y

def restore (t : ℕ) : Task :=
  match c.fromMail with
  | none => blank
  | some (i,_) => copy (spread v.s i.val Slot.updated 0 t true)

def displays (t : ℕ) : Task :=
  if t < 120*v.s.Q then
    let j := decide (60*v.s.Q ≤ t)
    let i := if j then v.s.next.P-1 else 0
    copy (spread v.s i (Slot.temp j) 0 (t%(60*v.s.Q)) false)
  else blank

def after (t : ℕ) : Task :=
  if t < 3*v.passCost then v.pass c (t/v.passCost) (t%v.passCost)
  else
    let u := t-3*v.passCost
    if u < v.gap then blank
    else if u < v.gap+v.s.Q then v.commit c
    else if u < 2*v.gap+v.s.Q then blank
    else
      let z := u-2*v.gap-v.s.Q
      if z < 60*v.s.Q then v.restore c z
      else v.displays (z-60*v.s.Q)

def total := v.refreshCost + 3*v.passCost + 2*v.gap + 181*v.s.Q

/-- For memory, the decoded effect of Update and Refresh
is the identity. The low tag distinguishes them only when
the high tag is set. Upper vacancy wipes the fields.
A central germ instead runs 19.13. -/
def previousProc (aux : ℕ) (x : Face) (word : ℕ) : Task :=
  let t := x.age - v.s.process
  if x.germ && decide (0 ≤ x.addr ∧ x.addr < v.s.Q) then v.lift t
  else if !x.member then blank
  else if word%4 == 1 then v.wipe t
  else if t < v.refreshCost then v.repair (word%4 == 3) t
  else v.after (symbol v.s aux word) (t-v.refreshCost)

end Visit
namespace Rain
/-- Same three §19.13 instructions and vote, at one logical tick for
each five physical ages. Finishes at the same U−2496Q as before. -/
def base (s : Level) := s.U - 10496*s.Q
def clock (s : Level) (a : ℕ) := min (base s) a + (a - base s) / 5
def width (s : Level) := 512*s.Q
/-- The terminal nonmember poll initializes both utility and the existing
    Hold registers from the same three old vote banks at one switch. -/
def poll : Task := assign fun o =>
  (o.majority Slot.util (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)).majority
    Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)

def work (v : Visit) (a : ℕ) :=
  let t := (a - base v.s) / 5
  if t < 3 * width v.s then
    v.work .color false .color (whole (Slot.vote (t / width v.s))) (t % width v.s)
  else poll

def due (v : Visit) (x : Face) :=
  x.live && decide (base v.s ≤ x.age ∧ x.age < base v.s + 8000*v.s.Q)

def mark (v : Visit) (x : Face) (rest : Task) :=
  if due v x then work v x.age else rest

def turn (s : Level) (j : Fin 3) := base s + j.val * width s
def verdict (s : Level) := base s + 3*width s

end Rain

namespace Visit
variable (v : Visit)
def proc (aux : ℕ) (x : Face) (word : ℕ) : Task :=
  let t := x.age - v.s.process
  if x.germ && decide (0 ≤ x.addr ∧ x.addr < v.s.Q) then Rain.mark v x (v.lift t)
  else if !x.member then Rain.mark v x blank
  else if word%4 == 1 then v.wipe t
  else if t < v.refreshCost then v.repair (word%4 == 3) t
  else v.after (symbol v.s aux word) (t-v.refreshCost)

def issue (aux : ℕ) (x : Face) (word : ℕ) : Task :=
  if v.s.process ≤ x.age ∧ x.age < v.s.growing then v.proc aux x word
  else if x.member then v.compute (clock v.s x.age)
  else blank

end Visit
end Gacs.Paper.Uniform.Live
