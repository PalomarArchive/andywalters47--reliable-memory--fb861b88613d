module

public import Gacs.Paper.Uniform.Awaken

/-! I → Upper.emit. Vacancy consults the two actual raw request
bits through §10's mask. A birth copies the left issuer's color
if present, otherwise the right issuer's or the prior center's.
This completes the old-triple choice of Edit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open scoped Classical Control
noncomputable section

def incoming (j : Bool) : Bit 69 (fun x => ((x.seen.side j).2.req (!j)).on) :=
  (requestIn (some j) (!j)).on

def birth : Gate 74 (fun x => Fourteen.birth (Control.requests x.seen)) :=
  Gate.and (atKind none .vac).widen
    (Gate.or (Gate.both (fun j => (atKind (some j) .vac).widen))
      (Gate.either (fun j => (incoming j).yes)))

def shade : Bit 73 (fun x => Control.birthColor x.seen) :=
  Bit.ite (incoming false).yes.widen (headIn (some false)).color.widen
    (Bit.ite (incoming true).yes (headIn (some true)).color.widen (headIn none).color.widen)

def birthHead : Block 85 (fun x => Binary.head x.s)
    (fun x => (Control.freshLatent x.seen).core.val.toHead) :=
  let h := headIn none
  HeadView.pack (d := 65) _ {
    kind := Rank.pure .latent
    addr := h.addr.widen
    age := h.age.widen
    color := shade
    doomed := h.doomed.widen }

def birthCell : Block 103 (fun x => Binary.cell x.s)
    (fun x => (Control.freshLatent x.seen).core.val) :=
  let c := cellIn none
  CellView.pack (d := 77) _ {
    head := birthHead
    growing := fun j => (c.growing j).widen
    creating := fun j => (c.creating j).widen
    size := c.size.widen
    dominant := c.dominant.widen
    stageStart := c.stageStart.widen
    stageEnd := c.stageEnd.widen
    frozen := c.frozen.widen }

def newborn : Change 103 (fun x => Control.freshLatent x.seen) :=
  ⟨birthCell,initialTimer.widen,Num.lit p₁,Num.lit 0⟩

def vacant : Change 105 (fun x => Control.birthEdit x.seen) :=
  Change.branch birth.widen newborn disappear.widen

def chosen : Change 139 (fun x => Control.change x.seen) :=
  Change.branch (atKind none .vac).widen vacant.widen
    (Change.branch (atKind none .latent).widen dormant.widen (living charged ending))

abbrev edit (x : Sample) := Control.change x.seen

def chosenCell : CellView 146 (fun x => (edit x).core.val) :=
  CellView.unpack (d := 131) _ chosen.core

def chosenHead : HeadView 150 (fun x => (edit x).core.val.toHead) :=
  HeadView.unpack (d := 138) _ chosenCell.head

def wasRetained : Gate 154 (fun x => Control.continuing x.seen (edit x)) :=
  Gate.and (livingAt none).widen (Rank.live chosenHead.kind)

def inactive : Gate 154 (fun x => (edit x).kind = .vac) :=
  Rank.eq chosenHead.kind (Rank.pure .vac)

end
end Gacs.Paper.Uniform.Template
