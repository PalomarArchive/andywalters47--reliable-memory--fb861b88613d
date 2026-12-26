module

public import Gacs.Paper.Uniform.Selection

/-! I → Upper.emit. Both Creating and the stored vacancy
count draw from the same two request expressions. Write Pin
on the member branch even when the edit has retired the site. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open scoped Classical Control
noncomputable section

abbrev Calls := ∀ j, RequestView 120 (fun x => Control.requestsStep x.seen j)

variable (r : Calls)

def onFace (j : Bool) : Bit 122 (fun x => Control.onFace x.seen j) :=
  Bit.or (r j).on (Bit.ofGate (Rank.live (wish j))).widen

def sending (j : Bool) : Bit 148 (fun x => (Control.writeCore x.seen (edit x).core).val.creating j) :=
  (Bit.ite (livingAt none).widen (onFace r j).widen (chosenCell.creating j)).rename
    (by
      intro x
      by_cases c : x.seen.center.2.core.val.kind.live <;>
        simp only [Control.writeCore,site,atSite,Control.D.kind,c,↓reduceIte])

def frozen : Signed 150 (fun x => (Control.writeCore x.seen (edit x).core).val.frozen.val) :=
  (Signed.ite (atKind none .member).widen freeze.pin.widen
    (Signed.ite (livingAt none).widen (Signed.lit 0) chosenCell.frozen)).rename
    (by
      intro x
      by_cases c : x.seen.center.2.core.val.kind.live <;>
        by_cases b : x.seen.center.2.core.val.kind = .member <;>
        simp only [Control.writeCore,site,atSite,Control.D.kind,c,b,↓reduceIte]; rfl)

def core : Block 178 (fun x => Binary.cell x.s)
    (fun x => (Control.assembled x.seen (edit x)).core.val) :=
  CellView.pack (d := 152) _ {
    head := chosenCell.head.widen
    growing := fun j => (chosenCell.growing j).widen
    creating := fun j => (sending r j).widen
    size := chosenCell.size.widen
    dominant := chosenCell.dominant.widen
    stageStart := chosenCell.stageStart.widen
    stageEnd := chosenCell.stageEnd.widen
    frozen := frozen.widen }

def watch : Block 180 (fun _ => Binary.watch)
    (fun x => (Control.assembled x.seen (edit x)).toWatch) :=
  WatchView.pack (d := 154) _ {
    tick := (Bit.not (watchIn none).tick).widen
    depth := fun j => (depth j).widen
    dying := fun j => (Bit.ite (atKind none .vac).widen (Bit.pure false)
      (dying j).widen).rename (by
        intro x
        by_cases c : x.seen.center.2.core.val.kind = .vac <;>
          simp only [Control.assembled,site,atSite,Control.D.kind,c,↓reduceIte])
    death := chosen.death.widen
    wish := fun j => (wish j).widen
    req := fun j => (RequestView.pack (d := 112) _ (r j)).widen
    healing := chosen.healing.widen
    decaying := (Bit.ite wasRetained decay.widen (Bit.pure false)).widen }

end
end Gacs.Paper.Uniform.Template
