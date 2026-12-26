module

public import Gacs.Paper.Uniform.LiveAttach
public import Gacs.Paper.Uniform.LiveCorridor

/-! I → §19.5. The sending and receiving ends of the narrow
argument copy are both the actual coupled writer. One prior
occupied center switch is enough to recover its two sizes.
A left read sees the sender's visible old utility field. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} (v : Literal p m) (z x : Sample)

def written (w : Writer) (a : Sample) := (Eval.projection Uniform.device
  (α := Eval.Buffer Tips) (Table.output w a)).2.2

def field (w : Writer) (a : Sample) :=
  Nat.ofBits ((a.slots.bus a.bottom).utilityOfAux (Table.output w a).2)

theorem fromLeft {w : Writer} {a b : Sample}
    (h : Table.data .left b.blur = field w a) :
    (pins b.blur).left = (written w a).1 :=
  congrArg (fun i => (Table.low (Eval.Track Uniform.device (Eval.Buffer Tips)) i).2.2.1) h

theorem fromCenter (w : Writer) (a : Sample) (g : Boot.Ports a) :
    (pins (Boot.observe w a g).blur).held = (written w a).2 := rfl

structure Job : Prop where
  sizes : z.slots = slots Access.fixed z.bottom
  room : 1 + Boot.P (machine v) + Boot.N (machine v) < z.bottom.Q

structure Seen : Prop where
  proper : Eval.Proper Uniform.device (Eval.Buffer Tips) x
  shape : Shape m x
  level : x.s = z.bottom
  previous : ∃ y : Sample, ∃ g : Boot.Ports y, x = Boot.observe (machine v) y g ∧
    Table.clean y ∧ Boot.fits y ∧ Boot.live y

namespace Seen
variable {v z x}
theorem lengths (e : Seen v z x) (j : Job v z) :
    Boot.stated x = Boot.N (machine v) ∧ Boot.prefixed x = Boot.P (machine v) := by
  obtain ⟨y,g,h,c,f,l⟩ := e.previous
  have r := j.room
  rw [← e.level,h] at r
  rw [h]
  exact Boot.metadata _ y g c f l r

theorem step (e : Seen v z x) (j : Job v z) :
    written (machine v) x = (layout (machine v) z).move (Boot.ordinal x)
      (elapsed x) (pins x.blur) := by
  obtain ⟨n,u⟩ := e.lengths j
  rw [written,transfer v x e.proper e.shape,actual (machine v) Access.fixed x.blur z e.level j.sizes
    ((Boot.centered x).trans n) ((Boot.prefix_center x).trans u)]
  rfl

end Seen
end
end Gacs.Paper.Uniform.Live.Desk

