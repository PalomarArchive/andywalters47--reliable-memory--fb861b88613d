module

public import Gacs.Paper.Uniform.HeadView
public import Gacs.Paper.Uniform.CellView
public import Gacs.Paper.Uniform.RecordView

/-! I → Upper.emit. Construct the actual canonical vacancy.
The empty record is not a zero word. In particular, the address
is at the germ center and ordinary delayed counters are preloaded,
while the correction meter has no stored support. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier Control Seventeen
open scoped Classical
noncomputable section

def middle : Signed 2 (fun x => center x.s) :=
  (Signed.ofNat (sizeQ.div (Num.lit 2))).rename
    (fun _ => Int.natCast_ediv _ 2)

/-- The fixed part of the vacancy has no level-dependent fields. -/
def reset : Control.Local where
  tick := false
  depth := fun _ => count 1
  dying := fun _ => false
  death := fresh p₁
  wish := fun _ => .latent
  req := fun _ => unloaded
  healing := 0
  decaying := false
  markWait := loaded _
  release := loaded _
  slowWait := loaded _
  passive := loaded _
  growWait := fun _ _ => loaded _
  marchWait := loaded _
  thawWait := loaded _
  syncWait := 0
  raise := false
  dir := false
  doomDepth := fun _ => count 1
  growDepth := fun _ _ => count 1
  approval := fun _ => false
  result := ⟨false,fun _ => false,false⟩

def blankHead : Block 20 (fun x => Binary.head x.s)
    (fun x => (blankData x.s).core.val.toHead) :=
  HeadView.pack (d := 0) _ {
    kind := Rank.pure .vac
    addr := middle.widen
    age := Num.lit 0
    color := Bit.pure false
    doomed := Bit.pure false }

def blankCell : Block 38 (fun x => Binary.cell x.s)
    (fun x => (blankData x.s).core.val) :=
  CellView.pack (d := 12) _ {
    head := blankHead
    growing := fun _ => Bit.pure false
    creating := fun _ => Bit.pure false
    size := Num.lit 0
    dominant := Bit.pure false
    stageStart := Num.lit 0
    stageEnd := Num.lit 0
    frozen := Signed.lit 0 }

def emptyRecord : Block 46 (fun x => Binary.record x.s) (fun x => blankData x.s) :=
  RecordView.pack (d := 30) _ {
    core := blankCell
    ends := fun _ => middle.widen
    residence := Num.lit 0
    localPart := Num.lit (numberOf Binary.localData reset) }

end
end Gacs.Paper.Uniform.Template
