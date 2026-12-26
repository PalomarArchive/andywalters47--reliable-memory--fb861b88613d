module

public import Gacs.Paper.Uniform.RegisterPair

/-! I → Upper.emit. Componentwise read and write of the
actual Binary.request format. Both directions use the same radix and
the stored fields in their original order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (D)
open scoped Classical
noncomputable section

structure RequestView (d : ℕ) (v : Sample → Seventeen.Request) where
  on : Bit d (fun x => ((v x).on))
  wait : Num d (fun x => ((v x).wait).val)

namespace RequestView
variable {d : ℕ}

def unpack (v : Sample → Seventeen.Request) (u : Block (d+8) (fun _ => Binary.request) v) :
    RequestView (d+9) v := by
  let r0 := split (fun _ => Binary.bit)
    (fun _ => Binary.number (Seventeen.creatingDelay+1))
    (fun x => ((v x).on, (v x).wait))
    (((fixedShift (Binary.bit))).widen (k := d+8) (by omega)) u
  exact {
    on := (Block.bit r0.1).widen (k := d+9) (by omega)
    wait := (Block.fin r0.2).widen (k := d+9) (by omega)
  }

def pack (v : Sample → Seventeen.Request) (t : RequestView (d+8) v) :
    Block (d+14) (fun _ => Binary.request) v := by
  let w0 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).on) :=
    (Bit.pack (t.on)).widen (k := d+12) (by omega)
  let w1 : Block (d+12) (fun _ => Binary.number (Seventeen.creatingDelay+1)) (fun x => (v x).wait) :=
    (Num.pack (fun x => (v x).wait) (t.wait)).widen (k := d+12) (by omega)
  let r0 := combine (fun _ => Binary.bit)
    (fun _ => Binary.number (Seventeen.creatingDelay+1))
    (fun x => ((v x).on, (v x).wait))
    (((fixedShift (Binary.bit))).widen (k := d+12) (by omega)) ((w0).widen (k := d+12) (by omega)) w1
  exact r0

end RequestView
end
end Gacs.Paper.Uniform.Template
