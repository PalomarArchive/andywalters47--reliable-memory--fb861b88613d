module

public import Gacs.Paper.Uniform.WriteField

/-! I → Upper.command. A single fixed four-instruction list:
D, utility, clear the input-only port strip, and write the order.
The spans depend on the level. The expressions do not. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

structure Rows where
  data : Sample → ℕ
  aux : Sample → ℕ
  order : Sample → ℕ
  d : Num 256 data
  u : Num 256 aux
  t : Num 256 order

namespace Rows
variable (w : Rows)

def code : Rules :=
  [writeField atZero atControl w.d,writeField atControl atUtility w.u,
   writeField atUtility atOrder (Num.lit (d := 0) 0),writeField atOrder atEnd w.t]

theorem legal (x : Sample) : wellFormed w.code x.F x.q := by
  intro I h
  simp only [code,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact declaration _ _ _ _ (by decide)

abbrev out (x : Sample) := runRules w.code x.F x.triple

def fill {n : ℕ} (v : Word n) (a b m : ℕ) := put v a b (Nine.binary m (b-a))

theorem exact_out (x : Sample) :
    w.out x =
      fill (fill (fill (fill x.triple.2.1 x.order x.q (w.order x))
        x.trailer x.order 0)
        (Binary.width x.s) x.trailer (w.aux x))
        0 (Binary.width x.s) (w.data x) := by
  rw [out,runRules,perform]
  generalize h : w.code = P
  have g : P.map (specialize x.F) =
      (code w).map (specialize x.F) := by rw [h]
  rw [g]
  simp only [code,List.map_cons,List.map_nil,pfor_cons,above,effect]
  rfl

/-- Pointwise, every bit comes from an actual field expression or
the zero filler, including on the two zero-utility and zero-packet
boundary cases. No output can retain a hidden side input. -/
theorem bits (x : Sample) (i : Fin x.q) :
    w.out x i =
      if i.val < Binary.width x.s then
        (w.data x).testBit i.val
      else if i.val < x.trailer then (w.aux x).testBit (i.val-Binary.width x.s)
      else if i.val < x.order then false
      else (w.order x).testBit (i.val-x.order) := by
  rw [exact_out]
  simp only [fill,put_test]
  simp only [Nat.zero_le,true_and,Nat.sub_zero,Nat.zero_testBit]
  have n : Binary.width x.s ≤ x.trailer := Nat.le_add_right _ _
  have m := narrow_room x
  by_cases a : i.val < Binary.width x.s
  · rw [ite_eq_left a,ite_eq_left a]
  rw [ite_eq_right a,ite_eq_right a]
  by_cases b : i.val < x.trailer
  · rw [ite_eq_left (by omega),ite_eq_left b]
  rw [ite_eq_right (by omega),ite_eq_right b]
  by_cases c : i.val < x.order
  · rw [ite_eq_left (by omega),ite_eq_left c]
  rw [ite_eq_right (by omega),ite_eq_right c,ite_eq_left (by omega)]

theorem control (x : Sample) (v : Control.D x.s)
    (e : w.data x = numberOf (Binary.record x.s) v) :
    (x.slots.bus x.bottom).controlOf (w.out x) = Binary.code v := by
  funext i
  change Fin (Binary.width x.s) at i
  change w.out x ⟨i.val,i.isLt.trans_le (atControl.room x)⟩ = _
  rw [bits,ite_eq_left i.isLt,e,numberOf]
  exact Nat.testBit_ofBits_lt _ _ i.isLt

theorem utility (x : Sample) (i : Fin x.slots.utility) :
    (x.slots.bus x.bottom).utilityOf (w.out x) i = (w.aux x).testBit i.val := by
  have h : Binary.width x.s+i.val < x.trailer := Nat.add_lt_add_left i.isLt _
  change w.out x ⟨Binary.width x.s+i.val,_⟩ = _
  rw [bits,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),ite_eq_left h]
  simp

theorem tag (x : Sample) (j : Bool) :
    (x.slots.bus x.bottom).tag (w.out x) j = (w.order x).testBit (if j then 1 else 0) := by
  have n : Binary.width x.s ≤ x.trailer := Nat.le_add_right _ _
  have m := narrow_room x
  let k := if j then 1 else 0
  have h : Binary.width x.s + x.slots.utility +
      ((x.slots.bus x.bottom).portBits + k) = x.order + k := (Nat.add_assoc _ _ _).symm
  change w.out x ⟨Binary.width x.s + x.slots.utility +
      ((x.slots.bus x.bottom).portBits + k),by rw [h]; unfold k; split <;> omega⟩ =
      (w.order x).testBit k
  rw [bits]
  simp only [h]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp

end Rows
end
end Gacs.Paper.Uniform.Template
