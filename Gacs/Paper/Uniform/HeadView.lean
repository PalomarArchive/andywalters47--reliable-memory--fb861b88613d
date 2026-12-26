module

public import Gacs.Paper.Uniform.RegisterPair

/-! I → Upper.emit. Componentwise read and write of the
actual Binary.head x.s format. Both directions use the same radix and
the stored fields in their original order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (D)
open scoped Classical
noncomputable section

structure HeadView (d : ℕ) (v : ∀ x : Sample, Head x.s) where
  kind : Rank d (fun x => ((v x).kind))
  addr : Signed d (fun x => ((v x).addr).val)
  age : Num d (fun x => ((v x).age).val)
  color : Bit d (fun x => ((v x).color))
  doomed : Bit d (fun x => ((v x).doomed))

namespace HeadView
variable {d : ℕ}

def unpack (v : ∀ x : Sample, Head x.s) (u : Block (d+8) (fun x => Binary.head x.s) v) :
    HeadView (d+12) v := by
  let r0 := split (fun _ => Binary.kind)
    (fun x => Binary.pair (Binary.address x.s) (Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.bit) (Binary.bit))))
    (fun x => ((v x).kind, (v x).addr, (v x).age, (v x).color, (v x).doomed))
    (((fixedShift (Binary.kind))).widen (k := d+8) (by omega)) u
  let r1 := split (fun x => Binary.address x.s)
    (fun x => Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.bit) (Binary.bit)))
    (fun x => ((v x).addr, (v x).age, (v x).color, (v x).doomed))
    ((shiftAddr).widen (k := d+9) (by omega)) r0.2
  let r2 := split (fun x => Binary.number x.s.U)
    (fun _ => Binary.pair (Binary.bit) (Binary.bit))
    (fun x => ((v x).age, (v x).color, (v x).doomed))
    ((shiftAge).widen (k := d+10) (by omega)) r1.2
  let r3 := split (fun _ => Binary.bit)
    (fun _ => Binary.bit)
    (fun x => ((v x).color, (v x).doomed))
    (((fixedShift (Binary.bit))).widen (k := d+11) (by omega)) r2.2
  exact {
    kind := (Block.rank r0.1).widen (k := d+12) (by omega)
    addr := (Block.address r1.1).widen (k := d+12) (by omega)
    age := (Block.fin r2.1).widen (k := d+12) (by omega)
    color := (Block.bit r3.1).widen (k := d+12) (by omega)
    doomed := (Block.bit r3.2).widen (k := d+12) (by omega)
  }

def pack (v : ∀ x : Sample, Head x.s) (t : HeadView (d+8) v) :
    Block (d+20) (fun x => Binary.head x.s) v := by
  let w0 : Block (d+12) (fun _ => Binary.kind) (fun x => (v x).kind) :=
    (Rank.pack (t.kind)).widen (k := d+12) (by omega)
  let w1 : Block (d+12) (fun x => Binary.address x.s) (fun x => (v x).addr) :=
    (Signed.address (fun x => (v x).addr) (t.addr)).widen (k := d+12) (by omega)
  let w2 : Block (d+12) (fun x => Binary.number x.s.U) (fun x => (v x).age) :=
    (Num.pack (fun x => (v x).age) (t.age)).widen (k := d+12) (by omega)
  let w3 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).color) :=
    (Bit.pack (t.color)).widen (k := d+12) (by omega)
  let w4 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).doomed) :=
    (Bit.pack (t.doomed)).widen (k := d+12) (by omega)
  let r3 := combine (fun _ => Binary.bit)
    (fun _ => Binary.bit)
    (fun x => ((v x).color, (v x).doomed))
    (((fixedShift (Binary.bit))).widen (k := d+12) (by omega)) ((w3).widen (k := d+12) (by omega)) w4
  let r2 := combine (fun x => Binary.number x.s.U)
    (fun _ => Binary.pair (Binary.bit) (Binary.bit))
    (fun x => ((v x).age, (v x).color, (v x).doomed))
    ((shiftAge).widen (k := d+14) (by omega)) ((w2).widen (k := d+14) (by omega)) r3
  let r1 := combine (fun x => Binary.address x.s)
    (fun x => Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.bit) (Binary.bit)))
    (fun x => ((v x).addr, (v x).age, (v x).color, (v x).doomed))
    ((shiftAddr).widen (k := d+16) (by omega)) ((w1).widen (k := d+16) (by omega)) r2
  let r0 := combine (fun _ => Binary.kind)
    (fun x => Binary.pair (Binary.address x.s) (Binary.pair (Binary.number x.s.U) (Binary.pair (Binary.bit) (Binary.bit))))
    (fun x => ((v x).kind, (v x).addr, (v x).age, (v x).color, (v x).doomed))
    (((fixedShift (Binary.kind))).widen (k := d+18) (by omega)) ((w0).widen (k := d+18) (by omega)) r1
  exact r0

end HeadView
end
end Gacs.Paper.Uniform.Template
