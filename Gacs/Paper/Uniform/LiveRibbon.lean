module

public import Gacs.Paper.Uniform.LiveRandomWire

/-! §§19.1–11. Systematic information projections for both wide
bands, using the actual two destination comparators. A scalar
result or random correction has zero wide contribution. Copy legs
have no pending call. Reserve the two transport pairs even on a
malformed descriptor. This projection does not correct damage,
or construct valid redundancy after a changed packet. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

def ribbon (u : Need) : Orders :=
  let k := u.output.slot
  if k = Slot.inner false ∨ k = Slot.inner true then {}
  else if u.scope.number ≤ 2 then ({} : Orders).pair k none u.input.slot
  else if u.scope.number = 5 ∨ u.scope.number = 6 then ({} : Orders).constant k false
  else {}

variable {m : ℕ} {w : Sample → Need}

def paired (d : Demand m 144 w) :
    Wiring m 154 (fun t => ({} : Orders).pair (w t).output.slot none (w t).input.slot) :=
  let l := d.input.slot.box (Flag.bit false)
  let r := d.input.slot.box (Flag.bit true)
  let a := Wiring.write (d:=145) Wiring.clear (d.output.slot.box (Flag.bit false))
    (Operation.copy (Link.home l.widen))
  Wiring.write (d:=147) a ((d.output.slot.box (Flag.bit true)).widen)
    (Operation.copy (Link.home r.widen))

def clearedPair (d : Demand m 144 w) :
    Wiring m 154 (fun t => ({} : Orders).constant (w t).output.slot false) :=
  let a := Wiring.write (d:=145) Wiring.clear (d.output.slot.box (Flag.bit false))
    (Operation.fixed (.fill false))
  Wiring.write (d:=147) a ((d.output.slot.box (Flag.bit true)).widen)
    (Operation.fixed (.fill false))

def ribbonRows (d : Demand m 144 w) :
    Wiring m 160 (fun t => ribbon (w t)) :=
  let dst := d.output.slot
  let inner := Test.either (dst.eq (Form.const (Slot.inner false)))
    (dst.eq (Form.const (Slot.inner true)))
  let noWord := Test.either (d.scope.eq (Form.const 5)) (d.scope.eq (Form.const 6))
  let ends := Wiring.choose noWord.widen (clearedPair d) Wiring.clear
  let pair := Wiring.choose (d.scope.le (Form.const 2)).widen (paired d).widen ends
  Wiring.choose inner.widen Wiring.clear pair

end
end Gacs.Paper.Uniform.Live.Systematic
