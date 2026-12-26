module

public import Gacs.Paper.Uniform.BootLength

/-! I → 19.5. Literal spelling of Interpr, the self-delimiting
binary length read by the fixed machine. Every digit has a
continuation bit. The final zero is required. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine
noncomputable section

private theorem symbol (s : Bits) (i : ℕ) (h : i < 2*s.length+1) :
    (Process.spelled s)[i]? =
      some (if i = 2*s.length then false
        else if i%2 = 0 then true else Nine.bitAt s (i/2)) := by
  induction s generalizing i with
  | nil =>
    rw [List.length_nil] at h
    rw [show i = 0 by omega]; rfl
  | cons b s ih =>
    rw [List.length_cons] at h ⊢
    rw [Process.spelled_cons]
    match i with
    | 0 => rw [ite_eq_right (by omega)]; rfl
    | 1 => rw [ite_eq_right (by omega)]; rfl
    | i+2 =>
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ,ih i (by omega)]
      rw [show (i+2)/2 = i/2 + 1 by omega,show (i+2)%2 = i%2 by omega]
      simp only [Nine.bitAt,List.getElem?_cons_succ]
      split_ifs <;> first | rfl | omega

/-- a is a one-based physical address, r the length of
Interpr, c the quotient already shifted to the low bit. -/
def digit (a r c : ℕ) :=
  if a = r then false else if (a-1) % 2 = 0 then true else decide (c % 2 = 1)

theorem header_digit (n a : ℕ) (l : 1 ≤ a) (u : a ≤ p n) :
    (number.write n)[a-1]? = some (digit a (p n) (n / 2^((a-1)/2))) := by
  have e : (digits n).length = n.log2+1 := List.length_ofFn
  change (Process.spelled (digits n))[a-1]? = _
  unfold p at u ⊢
  rw [symbol _ _ (by omega),e,digit]
  by_cases t : a = 2*(n.log2+1)+1
  · rw [ite_eq_left (by omega),ite_eq_left t]
  rw [ite_eq_right (by omega),ite_eq_right t]
  split
  · rfl
  have b : (a-1)/2 < (digits n).length := by omega
  rw [Nine.bitAt,List.getElem?_eq_getElem b,Option.getD_some]
  simp only [digits,Nine.binary,List.getElem_ofFn,Nat.testBit_eq_decide_div_mod_eq]

end
end Gacs.Paper.Uniform.Template.Boot
