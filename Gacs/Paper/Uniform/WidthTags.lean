module

public import Gacs.Paper.Uniform.WidthLoop

/-! I → 19.5. The fixed temporary operation dispatcher.
Interpreted as a top-level instruction, opcode 6 remains
majority. Only the formerly unused temporary tags change. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
noncomputable section
variable {m q : ℕ} {p : Bits}

def bindingAt (i : ℕ) : Function3 :=
  if i = 6 then measureBits.fromPort Prod.fst
  else if i = 7 then placeValue.fromPort Prod.fst
  else if i = 8 then symbol.fromPort (fun z : Bool × Bool × Bool => (z.2.1,z.1))
  else operationAt i

theorem binding_run (i a b c : ℕ) (hi : i ≤ 8) (ha : a < 2^q) (hb : b < 2^q)
    (e : 2*q+1 ≤ m) :
    (bindingAt i).Run m p (a,b,c) (24*m+13) (Nine.arithmetic a b i) false := by
  by_cases old : i ≤ 5
  · have t : numerical a b c i = Nine.arithmetic a b i := by interval_cases i <;> rfl
    rw [bindingAt,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),← t]
    exact (operation_run i a b c ha hb e).bound (by omega)
  have h := Nat.pow_le_pow_right (n := 2) (by decide) (show q ≤ m by omega)
  interval_cases i
  · exact ((measure_run (p := p) _ ha e).fromPort (A := TripleReg) Prod.fst (x := (a,b,c))
      (fun _ => rfl)).bound (by omega)
  · exact ((place_run (p := p) _ ha e).fromPort (A := TripleReg) Prod.fst (x := (a,b,c))
      (fun _ => rfl)).bound (by omega)
  exact ((at_bit (p := p) a b (ha.trans_le h) (hb.trans_le h) (by omega)).fromPort
    (A := TripleReg) (fun z : Bool × Bool × Bool => (z.2.1,z.1)) (x := (a,b,c)) (fun _ => rfl)).bound (by omega)

def combinator := dispatch bindingAt 8

theorem combinator_run (i a b c : ℕ) (hi : i ≤ 8) (l : i < 2^m)
    (ha : a < 2^q) (hb : b < 2^q) (e : 2*q+1 ≤ m) :
    combinator.Run m p (i,a,b,c) (24*m+77) (Nine.arithmetic a b i) false :=
  (dispatch_run _ 8 i _ _ _ hi l (binding_run i a b c hi ha hb e)).bound (by omega)

end
end Gacs.Paper.Uniform.Reader
