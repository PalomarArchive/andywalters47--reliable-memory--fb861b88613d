module

public import Gacs.Paper.Uniform.RegisterPair

/-! I → Upper.emit. Componentwise read and write of the
actual Binary.timer p₁ format. Both directions use the same radix and
the stored fields in their original order. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (D)
open scoped Classical
noncomputable section

structure TimerView (d : ℕ) (v : Sample → Timer p₁) where
  dying : Bit d (fun x => ((v x).dying))
  wait : Num d (fun x => ((v x).wait).val)

namespace TimerView
variable {d : ℕ}

def unpack (v : Sample → Timer p₁) (u : Block (d+8) (fun _ => Binary.timer p₁) v) :
    TimerView (d+9) v := by
  let r0 := split (fun _ => Binary.bit)
    (fun _ => Binary.number (p₁+1))
    (fun x => ((v x).dying, (v x).wait))
    (((fixedShift (Binary.bit))).widen (k := d+8) (by omega)) u
  exact {
    dying := (Block.bit r0.1).widen (k := d+9) (by omega)
    wait := (Block.fin r0.2).widen (k := d+9) (by omega)
  }

def pack (v : Sample → Timer p₁) (t : TimerView (d+8) v) :
    Block (d+14) (fun _ => Binary.timer p₁) v := by
  let w0 : Block (d+12) (fun _ => Binary.bit) (fun x => (v x).dying) :=
    (Bit.pack (t.dying)).widen (k := d+12) (by omega)
  let w1 : Block (d+12) (fun _ => Binary.number (p₁+1)) (fun x => (v x).wait) :=
    (Num.pack (fun x => (v x).wait) (t.wait)).widen (k := d+12) (by omega)
  let r0 := combine (fun _ => Binary.bit)
    (fun _ => Binary.number (p₁+1))
    (fun x => ((v x).dying, (v x).wait))
    (((fixedShift (Binary.bit))).widen (k := d+12) (by omega)) ((w0).widen (k := d+12) (by omega)) w1
  exact r0

end TimerView
end
end Gacs.Paper.Uniform.Template
