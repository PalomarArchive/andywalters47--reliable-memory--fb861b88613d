module

public import Gacs.Paper.Uniform.RegisterPair

/-! I → Upper.emit. Componentwise read and write of the
actual Binary.result format. Both directions use the same radix and
the stored fields in their original order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (D)
open scoped Classical
noncomputable section

structure DecisionView (d : ℕ) (v : Sample → Control.Decision) where
  doomed : Bit d (fun x => ((v x).doomed))
  growing : ∀ j, Bit d (fun x => ((v x).growing j))
  color : Bit d (fun x => ((v x).color))

namespace DecisionView
variable {d : ℕ}

def unpack (v : Sample → Control.Decision) (u : Block (d+8) (fun _ => Binary.result) v) :
    DecisionView (d+11) v := by
  let r0 := split (fun _ => Binary.bit)
    (fun _ => Binary.pair (Binary.both (Binary.bit)) (Binary.bit))
    (fun x => ((v x).doomed, (v x).growing, (v x).color))
    (((fixedShift (Binary.bit))).widen (k := d+8) (by omega)) u
  let r1 := split (fun _ => Binary.both (Binary.bit))
    (fun _ => Binary.bit)
    (fun x => ((v x).growing, (v x).color))
    (((fixedShift (Binary.both (Binary.bit)))).widen (k := d+9) (by omega)) r0.2
  exact {
    doomed := (Block.bit r0.1).widen (k := d+11) (by omega)
    growing := fun j => (Block.bit (separate (fun _ => Binary.bit) (fun x => (v x).growing)
      (((fixedShift (Binary.bit))).widen (k := d+10) (by omega)) r1.1 j)).widen (k := d+11) (by omega)
    color := (Block.bit r1.2).widen (k := d+11) (by omega)
  }

def pack (v : Sample → Control.Decision) (t : DecisionView (d+8) v) :
    Block (d+16) (fun _ => Binary.result) v := by
  let w0 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).doomed) :=
    (Bit.pack (t.doomed)).widen (k := d+12) (by omega)
  let w1 : Block (d+12) (fun _ => Binary.both (Binary.bit)) (fun x => (v x).growing) :=
    together (fun _ => Binary.bit) (fun x => (v x).growing)
      (((fixedShift (Binary.bit))).widen (k := d+10) (by omega)) (fun j => (Bit.pack (t.growing j)).widen (k := d+10) (by omega))
  let w2 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).color) :=
    (Bit.pack (t.color)).widen (k := d+12) (by omega)
  let r1 := combine (fun _ => Binary.both (Binary.bit))
    (fun _ => Binary.bit)
    (fun x => ((v x).growing, (v x).color))
    (((fixedShift (Binary.both (Binary.bit)))).widen (k := d+12) (by omega)) ((w1).widen (k := d+12) (by omega)) w2
  let r0 := combine (fun _ => Binary.bit)
    (fun _ => Binary.pair (Binary.both (Binary.bit)) (Binary.bit))
    (fun x => ((v x).doomed, (v x).growing, (v x).color))
    (((fixedShift (Binary.bit))).widen (k := d+14) (by omega)) ((w0).widen (k := d+14) (by omega)) r1
  exact r0

end DecisionView
end
end Gacs.Paper.Uniform.Template
