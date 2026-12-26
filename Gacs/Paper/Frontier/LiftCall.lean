module

public import Gacs.Paper.Uniform.LiveColour
public import Gacs.Paper.Frontier.LiftOperand

/-! §19.13. The narrow germ task sends the old address-zero
color along a single existing relay. Each site selects a bit of the
upper latent word and uses the existing scalar encoding schedule. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Emergence
open Twelve Template Parity Frontier
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {m n : ℕ} {D : Sample → Need}
open Access
open Start.LiftDigits (bit)
open Parity.Syntax (execute issued coord headerTerms slot)

variable (u : Demand m 144 D)

def hop : Operation m 69 (fun t => forward (D t).addr.toNat) :=
  Operation.choose ((Systematic.location u).eq (Form.const 0))
    (Operation.fixed (.copy (none,Live.Ribbon.color)))
    (Operation.fixed (.copy (some false,Systematic.relay)))

def digit : Operation m 73 (fun t => source (D t).level.next (D t).addr.toNat) :=
  let mark := fun b => Script.Token.readBit (Script.LiftOperand.idle b (Script.level u))
    (Systematic.location u).widen
  let useColor := Operation.choose ((Flag.yes (mark true)).widen (e:=69)) (hop u)
    (Operation.fixed (.fill false))
  Operation.choose ((Flag.yes (mark false)).widen (e:=71))
    (Operation.fixed (.fill true)) useColor

def rows : Wiring m 198 (fun t => encode (D t)) :=
  let prep := (line Systematic.relay ((hop u).widen (e:=73))).set Header.prepared (digit u)
  Parity.Syntax.issued u (headerTerms u) (Parity.Syntax.slot u).widen prep.widen

end
end Gacs.Paper.Uniform.Live.Recover.Emergence

namespace Gacs.Paper.Uniform.Live.HomeBand
open Twelve Template Parity Frontier
open scoped Classical
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
open Access

open Recover Recover.Emergence
open Start.LiftDigits (bit)
open Parity.Syntax (execute issued coord headerTerms slot cells fieldWidth fullCount redun Frames)
variable {m : ℕ} {D : Sample → Need} (u : Demand m 144 D)

/-- The stored signed address is already biased by two colony lengths.
Use its unsigned numerator and the local Q instruction. -/
def place : Form m 63 (fun t => position (D t).level (D t).addr) :=
  let a : Form m 62 (fun t => ((current t).head.addr + 2*(t.s.Q:ℤ)).toNat) :=
    Form.use ((headIn none).addr.up.rename (by
      intro t
      have h := (headIn none).addr.diff t
      change (((headIn none).addr.pos t : ℤ) - ((2*t.s.Q:ℕ):ℤ)) =
        (current t).head.addr at h
      push_cast at h
      change _ = ((current t).head.addr + 2*(t.s.Q:ℤ)).toNat
      omega))
  (a.mod (Names.address m).widen).change (by
    intro x _
    rw [u.sameLevel,u.sameAddr]
    rfl)

def folded :
    Frames m (fun t => Header.atLevel (D t).level (D t).output.slot)
      (fun t => position (D t).level (D t).addr) :=
  let w := (fieldWidth u).widen (e:=64)
  let n := (fullCount u).widen (e:=64)
  let x := (place u).widen (e:=64)
  let z := x.div w
  let a := (n.mul w).le x.widen
  let b := x.widen.lt ((n.add (Form.const 8)).mul w.widen)
  let k := Test.both a.widen b
  {size := cells u
   width := (fieldWidth u).widen
   lanes := Form.const 1
   count := (fullCount u).widen
   fromSlot := Form.const Header.prepared
   toSlot := redun u
   site := x
   data := x.widen
   back := (x.mod w).widen
   which := (Form.choose k ((z.sub n.widen).widen) (Form.const 8)).widen
   phase := (z.div (Form.const 1)).widen}

def hop : Operation m 69 (fun t => Emergence.forward (position (D t).level (D t).addr)) :=
  Operation.choose ((place u).eq (Form.const 0))
    (Operation.fixed (.copy (none,Live.Ribbon.color)))
    (Operation.fixed (.copy (some false,Systematic.relay)))

def digit : Operation m 73 (fun t => Emergence.source (D t).level.next (position (D t).level (D t).addr)) :=
  let mark := fun b => Script.Token.readBit (Script.LiftOperand.idle b (Script.level u))
    (place u).widen
  let useColor := Operation.choose ((Flag.yes (mark true)).widen (e:=69)) (hop u)
    (Operation.fixed (.fill false))
  Operation.choose ((Flag.yes (mark false)).widen (e:=71))
    (Operation.fixed (.fill true)) useColor

def rows : Wiring m 198 (fun t => write (D t)) :=
  let prep := (line Systematic.relay ((hop u).widen (e:=73))).set Header.prepared (digit u)
  Parity.Syntax.issued u (folded u) (Parity.Syntax.slot u).widen prep.widen


end
end Gacs.Paper.Uniform.Live.HomeBand
