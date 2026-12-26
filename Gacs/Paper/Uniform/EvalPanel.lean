module

public import Gacs.Paper.Uniform.EvalMarkers
public import Gacs.Paper.Uniform.EvalPack
public import Gacs.Paper.Uniform.EvalTape

/-! I → F, Algorithms 19.6 and 19.7. Three panels of six
literal bit lanes. Each source reads its own stable Cpt.Output
digit. Elsewhere the old visible neighbor on the source side
supplies the next bit. No received arbitrary flag is substituted
for a source digit. The corresponding service bound is separate. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier Table
open scoped Classical
noncomputable section

abbrev Slot := Fin 3 × Lane
abbrev Panel := Slot → Bool
abbrev Buffer (α : Type) := Panel × α

variable (M : Computer) (α : Type) [Fintype α] [Nonempty α]
def panel (k : Direction) (x : Sample) : Panel := (rest M (Buffer α) k x).1

def bitAt (x : Sample) := decide (cpt M (Buffer α) .center x 1 = binaryLetter true)

def relay (x : Sample) (i : Slot) :=
  if address x = (target x.s i.2:ℤ) then bitAt M α x
  else if address x < (target x.s i.2:ℤ) then panel M α .right x i
  else panel M α .left x i

def keep (x : Sample) (i : Slot) :=
  if collect x i.1 then relay M α x i else panel M α .center x i

def readPanel (k : Direction) : Wire 41 (fun x => panel M α k x.blur) :=
  lookup (strip M (Buffer α) k) (fun w => idx w.1)

def readDigit (k : Direction) (i : Slot) : Bit 47 (fun x => panel M α k x.blur i) :=
  lookup (readPanel M α k) (fun w => (w i).toNat)

def sourceBit : Bit 41 (fun x => bitAt M α x.blur) :=
  lookup (tape M (Buffer α) .center)
    (fun w => (decide (w 1 = binaryLetter true)).toNat)

def propagate (i : Slot) : Bit 71 (fun x => relay M α x.blur i) :=
  Bit.ite (p := fun x => address x.blur = (target x.blur.s i.2:ℤ))
    (atSource i.2).widen (sourceBit M α).widen
    (Bit.ite (p := fun x => address x.blur < (target x.blur.s i.2:ℤ))
      (before i.2).widen (readDigit M α .right i).widen (readDigit M α .left i).widen)

def latch (i : Slot) : Bit 73 (fun x => keep M α x.blur i) :=
  Bit.ite (p := fun x => collect x.blur i.1)
    (capture i.1).widen (propagate M α i) (readDigit M α .center i).widen

def panels : Wire 82 (fun x => keep M α x.blur) :=
  Table.build (f := fun x => keep M α x.blur) (latch M α)

end
end Gacs.Paper.Uniform.Template.Eval
