module

public import Gacs.Paper.Frontier.ReadLetter
public import Gacs.Paper.Uniform.LiveParityLiteral

/-! §§11.6, 19 → L. A specified machine and all its physical readers.
The layout is fixed by a single existence choice before the histories
and damage. Any positive K suffices for the numerical fields here.
No claim about executing the passes in a damaged colony. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Assembly
open Eleven SelfOrg Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access
open scoped Classical
noncomputable section

namespace Sized
variable {d : Goal} {K : ℕ} {p : Plan} {v : Literal p 128} (h : Sized d K v)

theorem headerWidth (n : ℕ) : Ribbon.Room (h.frame.lev n) h.degree := by
  unfold Ribbon.Room
  rw [Parity.Height.width (h.frame.lev n) h.scale]
  exact h.space n

def cable (n : ℕ) := Ribbon.wires h.frame n h.scale (h.headerWidth n)

def design := h.withReader h.cable

def text : h.design.Instructions := h.program h.cable

theorem stores (n : ℕ) (b : Bool) (t : (h.design.wire n).header.Data) :
    (h.design.wire n).random ((h.design.wire n).store b t) = b :=
  Ribbon.stores (p:=h.frame) (n:=n) h.scale (h.headerWidth n) b t

theorem random (n : ℕ) (t : (h.design.wire n).header.Data)
    (a : ∀ i, ((h.design.wire n).payload i).Data) :
    (h.design.floor (n+1)).L.rand ((h.design.reader n).tracks.pack t a) =
      (h.design.wire n).random t :=
  Ribbon.random (p:=h.frame) (n:=n) h.scale (h.headerWidth n) t a

/-- The color which the readers show, with the header and the payloads as data of the packets. -/
theorem hue_wires {q : Tower} {r n : ℕ} (ok : Parity.Height.Scale q.plan r) (room : Ribbon.Room (q.lev n) r)
    (t : (Ribbon.wires q n ok room).header.Data) (a : ∀ i, ((Ribbon.wires q n ok room).payload i).Data) :
    ((q.floor (n+1)).display ((Ribbon.wires q n ok room).reader.tracks.pack t a)).color 0 =
      (Ribbon.wires q n ok room).hue t := Ribbon.hue ok room t a

/-- From the tower to a design with these readers. -/
theorem hue_lift {r : Design} {q : Tower} {w : ∀ n, Wires q n} (e : r = ⟨q,w⟩)
    (g : ∀ (n : ℕ) (t : (w n).header.Data) (a : ∀ i, ((w n).payload i).Data),
      ((q.floor (n+1)).display ((w n).reader.tracks.pack t a)).color 0 = (w n).hue t)
    (n : ℕ) (t : (r.wire n).header.Data) (a : ∀ i, ((r.wire n).payload i).Data) :
    ((r.floor (n+1)).display ((r.reader n).tracks.pack t a)).color 0 = (r.wire n).hue t := by
  subst e
  exact g n t a

/-- For any copy of the readers, so that no kernel unfolds them. -/
theorem hue_of {q : Tower} {r n : ℕ} {w : Wires q n} (ok : Parity.Height.Scale q.plan r) (room : Ribbon.Room (q.lev n) r)
    (e : w = Ribbon.wires q n ok room) (t : w.header.Data) (a : ∀ i, (w.payload i).Data) :
    ((q.floor (n+1)).display (w.reader.tracks.pack t a)).color 0 = w.hue t := by
  subst e
  exact hue_wires ok room t a

theorem hue (n : ℕ) (t : (h.design.wire n).header.Data)
    (a : ∀ i, ((h.design.wire n).payload i).Data) :
    ((h.design.floor (n+1)).display ((h.design.reader n).tracks.pack t a)).color 0 =
      (h.design.wire n).hue t := by
  refine hue_lift (r:=h.design) (q:=h.frame) (w:=h.cable) rfl ?_ n t a
  intro n
  exact hue_of h.scale (h.headerWidth n) rfl

end Sized

end
end Gacs.Paper.Frontier.Assembly
