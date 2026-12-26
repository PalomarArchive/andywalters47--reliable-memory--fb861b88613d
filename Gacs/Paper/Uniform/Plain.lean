module

public import Gacs.Paper.Uniform.Writer

/-! I → Upper.emit. Concrete case with no §19 additions yet:
copy the old decision, preserve the low utility beneath the My-rules registers, issue no packet
transaction on occupied outputs. Normal erase still applies
to a vacant output. No vote or transport semantics follow
just from this control-only instantiation. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

def oldUtility (x : Sample) :=
  (x.slots.bus x.bottom).utilityOfAux x.data.center.2.2

private theorem utility_bit {s : Level} (b : Bus s) (d : Word b.control)
    (a : Word b.aux) (r : Bool) (adj : Bool → Bool) (i : Fin b.utility) :
    b.load d a r adj (Fin.castAdd b.tail (Fin.natAdd b.control i)) =
      b.utilityOfAux a i := by
  simp only [Bus.load,Bus.fields,Bus.tail,Fin.append_left,Fin.append_right]

theorem old_bits (x : Sample) :
    Nine.bits (Nine.cell x.triple .center) (Binary.width x.s) x.trailer =
      List.ofFn (oldUtility x) := by
  have k := atUtility.room x
  have z : x.trailer-Binary.width x.s = x.slots.utility := Nat.add_sub_cancel_left _ _
  apply List.ext_getElem
  · rw [slice_size _ _ _ k,List.length_ofFn,z]; rfl
  intro i _ h
  rw [List.length_ofFn] at h
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem,slice_bit _ _ _ k i (by rw [z]; exact h),List.getElem_ofFn]
  exact congrArg some (utility_bit (x.slots.bus x.bottom) _ _ _ _ ⟨i,h⟩)

def copied : Num 1 (fun x => Nat.ofBits (oldUtility x.blur)) :=
  (fetch .center atControl atUtility).rename (by
    intro x
    rw [old_bits,asNat_fn]
    rfl)

def plain : Writer where
  vote x := x.data.center.2.1.result
  mail x := Nat.ofBits (oldUtility x)
  order _ := 0
  voteCode := (localIn none).result.widen
  mailCode := copied.widen
  orderCode := Num.lit 0

end
end Gacs.Paper.Uniform.Template
