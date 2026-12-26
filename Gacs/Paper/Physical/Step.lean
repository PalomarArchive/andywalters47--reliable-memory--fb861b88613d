module

public import Gacs.Paper.Physical.Parcel
public import Gacs.Paper.Physical.Loader

/-! §§18–19 → Theorem 3.1. Execute the physical work tracks from a previous triple. No lower interpreter is available to simulate this level. -/

@[expose] public section

namespace Gacs.Paper.Physical
open Eleven Twelve Frontier Gacs.Paper.Uniform Uniform.Live
open Strong (Word)
open scoped Classical
noncomputable section

variable {s : Level}

abbrev Letter (s : Level) := Control.S s × Page s
abbrev Input (s : Level) := Ten.Input (Letter s)

/-- A suppressed peer has the same empty utility, initial
low index and zero packets as the simulated masked port. -/
def hidden (s : Level) : Page s :=
  ((Fintype.equivFin Cabinet).symm ⟨0, Fintype.card_pos_iff.mpr ⟨(silent s).1⟩⟩,
    ⟨0,by positivity⟩,fun _ _ => false)

def pages (i : Input s) : Ten.Input (Page s) :=
  ⟨i.center.2,fun j => if (i.side j).1.2.kind.live then (i.side j).2 else hidden s,
    i.adjacent⟩

def raw (i : Input s) := Live.ports i Prod.fst

def old (i : Input s) : Ten.Input (Live.Cell s Uniform.device.work) :=
  ⟨cell i.center.1 i.center.2,
   fun j => cell (i.side j).1 ((pages i).side j),i.adjacent⟩

def config (s : Level) (p : Access.Plan) : Live.Config :=
  ⟨p.mode,p.setup,(slots s).utility⟩

def switch (p : Access.Plan) (i : Input s) := Live.switchWith p.codec (config s p) (old i)

def plain (v : Ten.Input (Page s)) : Desk.Pins :=
  ⟨fun k => (memory v.center).narrow (Live.low (Slot.arg k)),
   fun j => (memory v.center).narrow (Ribbon.arg j),
   (v.side false).1.2.2.1,v.center.1.2.2.2⟩

def pins (a : ℕ) (hue : Bool) (v : Ten.Input (Page s)) : Desk.Pins :=
  (plain v).brush (decide (a = Template.Eval.place s.next .ink)) hue

def work (P : Nine.Rules) (i : Input s) : Nine.Full Uniform.device.work × Bool × Bool :=
  let c := clock s i.center.1.2.core.val.age.val
  let v := pages i
  let a := i.center.1.2.core.val.addr.val.toNat
  let elapsed := c.tick - (2*c.unit - 2*s.Q)
  let q := pins a i.center.1.2.core.val.color v
  let move := (geometry s P).move a elapsed q
  let tape := if c.reset then reset s P a q.held
    else if c.march then Nine.marching Uniform.device
      ((v.side false).1.1,v.center.1.1,(v.side true).1.1)
    else v.center.1.1
  (tape,move)

/-- Both mailbox and payload use actual old operands. The
new panel comes from the three distributed banks, separately
from the serial computation tape and transfer pair. -/
def write (P : Nine.Rules) (p : Access.Plan) (i : Input s) : Page s :=
  let a := (switch p i).effect
  let r := work P i
  ((r.1,fun k => a.mail.votes.localBits k.1 k.2,r.2),
    ⟨Store.store s a.mail,Store.fits s a.mail⟩,
    Mail.deliver (s:=s) (n:=s.P) a.orders (Live.ports (pages i) (fun z => z.2.2)))

/-- The physical command cannot overwrite the head, clocks
or address. Regardless of the incoming data, the same actual
controller ran on the old physical ports. -/
theorem control (p : Access.Plan) (i : Input s) :
    (switch p i).control =
    Control.put (Control.step s (raw i)) (switch p i).effect.vote := rfl

theorem result (p : Access.Plan) (i : Input s) :
    (switch p i).effect.vote =
    if i.center.1.2.core.val.age.val + 1 = s.process then
      Live.decision (memory i.center.2).votes else i.center.1.2.result := by
  change (if decide (i.center.1.2.core.val.age.val + 1 = s.process) then
    Live.decision (memory i.center.2).votes else i.center.1.2.result) = _
  simp only [decide_eq_true_eq]

end
end Gacs.Paper.Physical
