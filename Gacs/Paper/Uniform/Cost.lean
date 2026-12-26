module

public import Gacs.Paper.S09.Interpret

/-! I → F, §§9.14, 19.5. Name resolution and operand inspection
for one fixed serialized template. Charge an entire tape traversal
per endpoint reference, including all repeated occurrences. This
is a traversal budget, separate from realization on a computer. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine
open Strong (Triple)
noncomputable section

/-- Two endpoint reads per guard term, argument and target, plus
one possible named data read. This includes literal endpoints. -/
def scans (I : Instruction) : ℕ :=
  2*((I.tests.map (fun a => a.1.length)).sum + I.args.length + 1) + 1

def passes (P : Rules) : ℕ := (P.map scans).sum + 1

private theorem tests_bound (cs : List Inequality) :
    (cs.map (fun a => a.1.length)).sum ≤ ((many inequality).write cs).length := by
  change _ ≤ (writeMany inequality cs).length
  induction cs with
  | nil => simp
  | cons a cs ih =>
    have e : a.1.length ≤ (inequality.write a).length := by
      change _ ≤ (writeMany (pair integer fieldArg) a.1 ++ integer.write a.2).length
      rw [List.length_append,many_size]
      omega
    rw [List.map_cons,List.sum_cons,writeMany,List.length_cons,List.length_append]
    omega

/-- Charging every endpoint does not require a program-size-independent
bound on the number of terms in a comparison. -/
theorem scans_fit (I : Instruction) : scans I ≤ 3*((instruction.write I).length+1) := by
  have h := tests_bound I.tests
  have k : I.args.length ≤ ((many fieldArg).write I.args).length := by
    change _ ≤ (writeMany fieldArg I.args).length
    rw [many_size]; omega
  change scans I ≤ 3*(((many inequality).write I.tests ++
    (slice.write I.target ++ (operation.write I.op ++ (many fieldArg).write I.args))).length+1)
  simp only [List.length_append,scans]
  omega

/-- Include the initial pass over the whole tape. -/
theorem passes_fit (P : Rules) : passes P ≤ 3*(rules.write P).length := by
  rw [rules_length]
  unfold passes
  induction P with
  | nil => simp
  | cons I P ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := scans_fit I
    omega

/-- Every guard and RHS endpoint can make its own complete pass over
Interpr, My-rules, all parameters and the three unpadded arguments,
within the stated time scale. The text is never a specialized listing. -/
theorem lookup_time (p : Bits) (P : Rules) (F : Params) {q : ℕ} (r : Triple q) (h : 0 < q) :
    passes P * (inputText p P F r).length ≤
      workTime (3*(p.length+3)) (text P F).length q := by
  let n := (text P F).length
  have f : passes P ≤ 3*(n+1) := (passes_fit P).trans (Nat.mul_le_mul_left _ (by
    unfold n
    rw [text_length]; omega))
  have e : (inputText p P F r).length ≤ (p.length+3)*(n+1)*q := by
    rw [input_length]
    have a := Nat.mul_le_mul_left n h
    have b := Nat.mul_le_mul_left p.length (show 1 ≤ (n+1)*q by
      exact Nat.mul_pos (Nat.succ_pos _) h)
    rw [Nat.mul_one] at a b
    change p.length+n+3*q ≤ _
    rw [mul_assoc,add_mul]
    rw [show (n+1)*q = n*q+q by ring] at b ⊢
    omega
  exact (Nat.mul_le_mul f e).trans_eq (by unfold workTime n; ring)

/-- A named boundary selects the little-endian parameter and
does not write the specialized instruction into My-rules. -/
theorem frame_digits (F : Params) (i a : ℕ) (h : F[i]? = some (digits a)) :
    resolve F (.frame i) = .literal a := by
  simp only [resolve,h,Option.getD_some,digits_value]

end
end Gacs.Paper.Uniform
