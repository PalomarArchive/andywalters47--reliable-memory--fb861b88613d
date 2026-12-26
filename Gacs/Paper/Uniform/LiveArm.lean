module

public import Gacs.Paper.Uniform.LiveArmStack
public import Gacs.Paper.Uniform.LiveCalendar
public import Gacs.Paper.Uniform.LiveDirectory
public import Gacs.Paper.Uniform.LiveGather

/-! §§19–20. Two reads from the same installed codec circuit family,
then the scalar majority command at the existing 216-layer input. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Protection
open Twelve Twenty Template Access Parity
open scoped Classical
noncomputable section

variable (m : ℕ) (p : Plan)

theorem priced (u : Visit) : u.passCost = afterRead u + u.code := by
  unfold Visit.passCost afterRead startArgs
  omega

abbrev clockAt := Access.visit p
def since (t : Sample) := (current t).head.age - begin ((clockAt p) t)
def pulseAt (t : Sample) := (since p) t % ((clockAt p) t).passCost
def passAt (t : Sample) := (since p) t / ((clockAt p) t).passCost

def elapsed : Form m 64 (since p) :=
  ((Calendar.elapsed m).sub (Calendar.refresh m p).widen).change
    (by intro t _; exact Nat.sub_sub _ _ _)
def atPass : Form m 65 (pulseAt p) := (elapsed m p).mod (Calendar.pass m p).widen
def number : Form m 65 (passAt p) := (elapsed m p).div (Calendar.pass m p).widen

def args : Form m 3 (fun t => startArgs ((clockAt p) t)) :=
  (Calendar.gap m p).add (Names.address m).widen

def startRead : Form m 4 (fun t => readStart ((clockAt p) t)) :=
  (args m p).add (Calendar.multiple m p 3)

def readyAt : Form m 5 (fun t => gateStart ((clockAt p) t)) :=
  (startRead m p).add (Calendar.fee m p).widen

def writeAt : Form m 7 (fun t => afterRead ((clockAt p) t)) :=
  ((Calendar.pass m p).sub (Calendar.fee m p).widen).change (by
    intro t _
    rw [priced]
    exact Nat.add_sub_cancel _ _)

def first (t : Sample) : Need :=
  ⟨t.s,(current t).head.addr,(pulseAt p) t-readStart ((clockAt p) t),.complement,
    true,whole Slot.buffer,whole resultSlot⟩

def second (t : Sample) : Need :=
  ⟨t.s,(current t).head.addr,(pulseAt p) t-afterRead ((clockAt p) t),.complement,
    false,whole resultSlot,whole (Slot.vote ((passAt p) t))⟩

def firstNeed : Demand m 144 (first p) :=
  ⟨fun _ => rfl,fun _ => rfl,((atPass m p).sub (startRead m p).widen).widen,
   Form.const Scope.complement.number,Flag.bit true,
   TapeName.fixed _,TapeName.fixed _⟩

def secondNeed : Demand m 144 (second p) :=
  ⟨fun _ => rfl,fun _ => rfl,((atPass m p).sub (writeAt m p).widen).widen,
   Form.const Scope.complement.number,Flag.bit false,
   TapeName.fixed _,TapeName.bank ((Form.const 5).add (number m p)).widen (Form.const 0)⟩

def fixedPair (p : Pair) : Duo m 1 (fun _ => p) :=
  ⟨Flag.bit _,Form.const _,Form.const _⟩
def static (o : Orders) : Wiring m 1 (fun _ => o) :=
  ⟨fixedPair m o.put,fixedPair m o.get,fun _ => Link.fixed _,fun _ => Operation.fixed _⟩

def blankRest : Wiring m 69 (fun t =>
    if ((clockAt p) t).addr.toNat = Desk.stem Access.fixed t.s then {}
    else ({} : Orders).constant resultSlot false) :=
  Wiring.choose ((Access.ordinal m).eq (Desk.beginWord m Access.fixed).widen)
    Wiring.clear (static m _).widen

def physical (wires : ∀ {D : Sample → Need}, Demand m 144 D → CircuitRows p m D) : Wiring m 206 (fun t =>
    pass (Desk.stem Access.fixed t.s) p.codec ((clockAt p) t) ((passAt p) t) ((pulseAt p) t)) :=
  let earlier (z : Sample → ℕ) (e : Form m 65 z) := (atPass m p).lt e
  let r := (wires (firstNeed m p)).narrow
  let w := (wires (secondNeed m p)).narrow
  let rest := Syntax.branch ((earlier _ (writeAt m p).widen).widen (e:=202))
    (blankRest m p).widen w
  let read := Syntax.branch ((earlier _ (readyAt m p).widen).widen (e:=203)) r rest.widen
  let gap := Syntax.branch ((earlier _ (startRead m p).widen).widen (e:=203)) Wiring.clear read
  let copies := Syntax.branch ((earlier _ (args m p).widen).widen (e:=203)) (static m copyPair).widen gap
  Syntax.branch ((earlier _ (Calendar.gap m p).widen).widen (e:=204)) Wiring.clear copies.widen
def stages : Form m 7 (fun t => 3*((clockAt p) t).passCost) :=
  (Form.const 3).mul (Calendar.pass m p)

def edge : Form m 8 (fun t => cut ((clockAt p) t)) :=
  (stages m p).add (Calendar.gap m p).widen

def swept (wires : ∀ {D : Sample → Need}, Demand m 144 D → CircuitRows p m D) : Wiring m 207 (fun t =>
    branch (Desk.stem Access.fixed t.s) p.codec ((clockAt p) t) ((since p) t)) :=
  let a := (elapsed m p).lt (stages m p).widen
  let b := ((elapsed m p).add (Calendar.Q m 2).widen).lt (edge m p).widen
  let c := ((elapsed m p).add (Names.address m).widen).lt (edge m p).widen
  let writing := Wiring.choose c (static m tally).widen (static m install).widen
  let late := Wiring.choose b.widen Wiring.clear writing
  Syntax.branch (a.widen (e:=205)) (physical m p wires) late.widen

def fromAge : Form m 64 (fun t => begin ((clockAt p) t)) :=
  (Form.use (m:=m) (f := fun t => t.s.process) Template.process).widen.add
    (Calendar.refresh m p).widen

def enabled : Test m 71 (fun t =>
    ((current t).head.member && decide
      (begin ((clockAt p) t) ≤ (current t).head.age ∧ (current t).head.age < endAt ((clockAt p) t))) = true) :=
  let lo := (fromAge m p).le (age m).widen
  let hi := (age m).widen.lt ((fromAge m p).add (edge m p).widen)
  let active := Test.flag (Test.both lo.widen hi)
  Flag.yes (Flag.both (Access.member m).widen active.widen)

/-- The Process branch and the entire old fallback merge fit the original
216-depth order input. The fallback has the long side of the postfix test. -/
def installArm (wires : ∀ {D : Sample → Need}, Demand m 144 D → CircuitRows p m D) :
    Access.Arm p m := fun x y =>
  Syntax.branch ((enabled m p).widen (e:=214)) (swept m p wires).widen (x.merge y)

end
end Gacs.Paper.Uniform.Live.Protection

