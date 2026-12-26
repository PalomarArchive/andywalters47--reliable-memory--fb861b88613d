module

public import Gacs.Paper.Uniform.RegisterPair

/-! I → Upper.emit. Componentwise read and write of the
actual Binary.cell x.s format. Both directions use the same radix and
the stored fields in their original order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (D)
open scoped Classical
noncomputable section

structure CellView (d : ℕ) (v : ∀ x : Sample, Cell x.s) where
  head : Block d (fun x => Binary.head x.s) (fun x => ((v x).toHead))
  growing : ∀ j, Bit d (fun x => ((v x).growing j))
  creating : ∀ j, Bit d (fun x => ((v x).creating j))
  size : Num d (fun x => ((v x).size).val)
  dominant : Bit d (fun x => ((v x).dominant))
  stageStart : Num d (fun x => ((v x).stageStart).val)
  stageEnd : Num d (fun x => ((v x).stageEnd).val)
  frozen : Signed d (fun x => ((v x).frozen).val)

namespace CellView
variable {d : ℕ}

def unpack (v : ∀ x : Sample, Cell x.s) (u : Block (d+8) (fun x => Binary.cell x.s) v) :
    CellView (d+15) v := by
  let r0 := split (fun x => Binary.head x.s)
    (fun x => Binary.pair (Binary.both (Binary.bit)) (Binary.pair (Binary.both (Binary.bit)) (Binary.pair (Binary.number (5*x.s.Q+1)) (Binary.pair (Binary.bit) (Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin)))))))
    (fun x => ((v x).toHead, (v x).growing, (v x).creating, (v x).size, (v x).dominant, (v x).stageStart, (v x).stageEnd, (v x).frozen))
    ((shiftHead).widen (k := d+8) (by omega)) u
  let r1 := split (fun _ => Binary.both (Binary.bit))
    (fun x => Binary.pair (Binary.both (Binary.bit)) (Binary.pair (Binary.number (5*x.s.Q+1)) (Binary.pair (Binary.bit) (Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin))))))
    (fun x => ((v x).growing, (v x).creating, (v x).size, (v x).dominant, (v x).stageStart, (v x).stageEnd, (v x).frozen))
    (((fixedShift (Binary.both (Binary.bit)))).widen (k := d+9) (by omega)) r0.2
  let r2 := split (fun _ => Binary.both (Binary.bit))
    (fun x => Binary.pair (Binary.number (5*x.s.Q+1)) (Binary.pair (Binary.bit) (Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin)))))
    (fun x => ((v x).creating, (v x).size, (v x).dominant, (v x).stageStart, (v x).stageEnd, (v x).frozen))
    (((fixedShift (Binary.both (Binary.bit)))).widen (k := d+10) (by omega)) r1.2
  let r3 := split (fun x => Binary.number (5*x.s.Q+1))
    (fun x => Binary.pair (Binary.bit) (Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin))))
    (fun x => ((v x).size, (v x).dominant, (v x).stageStart, (v x).stageEnd, (v x).frozen))
    ((shiftSize).widen (k := d+11) (by omega)) r2.2
  let r4 := split (fun _ => Binary.bit)
    (fun x => Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin)))
    (fun x => ((v x).dominant, (v x).stageStart, (v x).stageEnd, (v x).frozen))
    (((fixedShift (Binary.bit))).widen (k := d+12) (by omega)) r3.2
  let r5 := split (fun x => Binary.number x.s.U)
    (fun x => Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin))
    (fun x => ((v x).stageStart, (v x).stageEnd, (v x).frozen))
    ((shiftAge).widen (k := d+13) (by omega)) r4.2
  let r6 := split (fun x => Binary.number (x.s.U+5*x.s.plan.R*x.s.Q))
    (fun _ => Binary.pin)
    (fun x => ((v x).stageEnd, (v x).frozen))
    ((shiftEnd).widen (k := d+14) (by omega)) r5.2
  exact {
    head := (r0.1).widen (k := d+15) (by omega)
    growing := fun j => (Block.bit (separate (fun _ => Binary.bit) (fun x => (v x).growing)
      (((fixedShift (Binary.bit))).widen (k := d+10) (by omega)) r1.1 j)).widen (k := d+15) (by omega)
    creating := fun j => (Block.bit (separate (fun _ => Binary.bit) (fun x => (v x).creating)
      (((fixedShift (Binary.bit))).widen (k := d+11) (by omega)) r2.1 j)).widen (k := d+15) (by omega)
    size := (Block.fin r3.1).widen (k := d+15) (by omega)
    dominant := (Block.bit r4.1).widen (k := d+15) (by omega)
    stageStart := (Block.fin r5.1).widen (k := d+15) (by omega)
    stageEnd := (Block.fin r6.1).widen (k := d+15) (by omega)
    frozen := (Block.pin r6.2).widen (k := d+15) (by omega)
  }

def pack (v : ∀ x : Sample, Cell x.s) (t : CellView (d+8) v) :
    Block (d+26) (fun x => Binary.cell x.s) v := by
  let w0 : Block (d+12) (fun x => Binary.head x.s) (fun x => (v x).toHead) :=
    ((t.head)).widen (k := d+12) (by omega)
  let w1 : Block (d+12) (fun _ => Binary.both (Binary.bit)) (fun x => (v x).growing) :=
    together (fun _ => Binary.bit) (fun x => (v x).growing)
      (((fixedShift (Binary.bit))).widen (k := d+10) (by omega)) (fun j => (Bit.pack (t.growing j)).widen (k := d+10) (by omega))
  let w2 : Block (d+12) (fun _ => Binary.both (Binary.bit)) (fun x => (v x).creating) :=
    together (fun _ => Binary.bit) (fun x => (v x).creating)
      (((fixedShift (Binary.bit))).widen (k := d+10) (by omega)) (fun j => (Bit.pack (t.creating j)).widen (k := d+10) (by omega))
  let w3 : Block (d+12) (fun x => Binary.number (5*x.s.Q+1)) (fun x => (v x).size) :=
    (Num.pack (fun x => (v x).size) (t.size)).widen (k := d+12) (by omega)
  let w4 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).dominant) :=
    (Bit.pack (t.dominant)).widen (k := d+12) (by omega)
  let w5 : Block (d+12) (fun x => Binary.number x.s.U) (fun x => (v x).stageStart) :=
    (Num.pack (fun x => (v x).stageStart) (t.stageStart)).widen (k := d+12) (by omega)
  let w6 : Block (d+12) (fun x => Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (fun x => (v x).stageEnd) :=
    (Num.pack (fun x => (v x).stageEnd) (t.stageEnd)).widen (k := d+12) (by omega)
  let w7 : Block (d+12) (fun _ => Binary.pin) (fun x => (v x).frozen) :=
    (Signed.pin (fun x => (v x).frozen) (t.frozen)).widen (k := d+12) (by omega)
  let r6 := combine (fun x => Binary.number (x.s.U+5*x.s.plan.R*x.s.Q))
    (fun _ => Binary.pin)
    (fun x => ((v x).stageEnd, (v x).frozen))
    ((shiftEnd).widen (k := d+12) (by omega)) ((w6).widen (k := d+12) (by omega)) w7
  let r5 := combine (fun x => Binary.number x.s.U)
    (fun x => Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin))
    (fun x => ((v x).stageStart, (v x).stageEnd, (v x).frozen))
    ((shiftAge).widen (k := d+14) (by omega)) ((w5).widen (k := d+14) (by omega)) r6
  let r4 := combine (fun _ => Binary.bit)
    (fun x => Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin)))
    (fun x => ((v x).dominant, (v x).stageStart, (v x).stageEnd, (v x).frozen))
    (((fixedShift (Binary.bit))).widen (k := d+16) (by omega)) ((w4).widen (k := d+16) (by omega)) r5
  let r3 := combine (fun x => Binary.number (5*x.s.Q+1))
    (fun x => Binary.pair (Binary.bit) (Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin))))
    (fun x => ((v x).size, (v x).dominant, (v x).stageStart, (v x).stageEnd, (v x).frozen))
    ((shiftSize).widen (k := d+18) (by omega)) ((w3).widen (k := d+18) (by omega)) r4
  let r2 := combine (fun _ => Binary.both (Binary.bit))
    (fun x => Binary.pair (Binary.number (5*x.s.Q+1)) (Binary.pair (Binary.bit) (Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin)))))
    (fun x => ((v x).creating, (v x).size, (v x).dominant, (v x).stageStart, (v x).stageEnd, (v x).frozen))
    (((fixedShift (Binary.both (Binary.bit)))).widen (k := d+20) (by omega)) ((w2).widen (k := d+20) (by omega)) r3
  let r1 := combine (fun _ => Binary.both (Binary.bit))
    (fun x => Binary.pair (Binary.both (Binary.bit)) (Binary.pair (Binary.number (5*x.s.Q+1)) (Binary.pair (Binary.bit) (Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin))))))
    (fun x => ((v x).growing, (v x).creating, (v x).size, (v x).dominant, (v x).stageStart, (v x).stageEnd, (v x).frozen))
    (((fixedShift (Binary.both (Binary.bit)))).widen (k := d+22) (by omega)) ((w1).widen (k := d+22) (by omega)) r2
  let r0 := combine (fun x => Binary.head x.s)
    (fun x => Binary.pair (Binary.both (Binary.bit)) (Binary.pair (Binary.both (Binary.bit)) (Binary.pair (Binary.number (5*x.s.Q+1)) (Binary.pair (Binary.bit) (Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.number (x.s.U+5*x.s.plan.R*x.s.Q)) (Binary.pin)))))))
    (fun x => ((v x).toHead, (v x).growing, (v x).creating, (v x).size, (v x).dominant, (v x).stageStart, (v x).stageEnd, (v x).frozen))
    ((shiftHead).widen (k := d+24) (by omega)) ((w0).widen (k := d+24) (by omega)) r1
  exact r0

end CellView
end
end Gacs.Paper.Uniform.Template
