module

public import Gacs.Paper.S09.Slices

/-! String conventions for 9.14 and Interpr. To make the sizes
of program text and parameter strings explicit, store a list with
one continuation bit per element and a final zero bit. Numeric
literals have binary digits. This specifies the syntax and parser,
without asserting a cellular running time. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

variable {A B : Type}

structure Script (A : Type) where
  write : A → Bits
  parse : Bits → Option (A × Bits)
  correct : ∀ a r, parse (write a ++ r) = some (a,r)

def bit : Script Bool where
  write b := [b]
  parse
    | [] => none
    | j :: r => some (j,r)
  correct _ _ := rfl

def pair (s : Script A) (t : Script B) : Script (A × B) where
  write p := s.write p.1 ++ t.write p.2
  parse bs := do
    let (a,r) ← s.parse bs
    let (b,u) ← t.parse r
    some ((a,b),u)
  correct a r := by simp [s.correct,t.correct]

def usingScript (c : Script A) (toA : B → A) (fromA : A → B) (back : ∀ b, fromA (toA b) = b) :
    Script B where
  write x := c.write (toA x)
  parse bs := (c.parse bs).map fun p => (fromA p.1,p.2)
  correct b r := by simp [c.correct,back]

variable (c : Script A)

def writeMany : List A → Bits
  | [] => [false]
  | x::xs => true :: (c.write x ++ writeMany xs)

def parseMany : ℕ → Bits → Option (List A × Bits)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false::r => some ([],r)
  | n+1, true::r => do
    let (x,s) ← c.parse r
    let (xs,t) ← parseMany n s
    some (x::xs,t)

/-- Total length includes the actual code of every member,
one continuation bit per entry and one final bit. -/
theorem many_size (xs : List A) :
    (writeMany c xs).length = (xs.map (fun a => (c.write a).length)).sum + xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeMany,List.length_cons,List.length_append,List.map_cons,List.sum_cons,ih]
    omega

/-- A list consumes its own program bits and leaves the next
parameter or argument exactly in place. -/
theorem many_correct (xs : List A) (r : Bits) (n : ℕ) (fuel : xs.length < n) :
    parseMany c n (writeMany c xs ++ r) = some (xs,r) := by
  induction xs generalizing n with
  | nil => cases n with
    | zero => omega
    | succ => rfl
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      have l : xs.length < n := by simp at fuel; exact fuel
      simp [parseMany,writeMany,c.correct,ih n l]

def many : Script (List A) where
  write := writeMany c
  parse b := parseMany c b.length b
  correct xs r := many_correct c xs r _ (by rw [List.length_append,many_size]; omega)

/-- A script is uniquely determined by its self-delimiting
bits, even in the presence of a following suffix. -/
theorem script_unique {a b : A} {r t : Bits} (h : c.write a ++ r = c.write b ++ t) :
    a = b ∧ r = t := by
  have e := congrArg c.parse h
  simpa only [c.correct,Option.some.injEq,Prod.mk.injEq] using e

def binary (n w : ℕ) : Bits := List.ofFn fun i : Fin w => n.testBit i.val

/-- Fixed-width binary output retains exactly the low w bits. -/
theorem binary_value (n w : ℕ) : asNat (binary n w) = n % 2^w := by
  rw [binary,asNat_fn,Nat.ofBits_testBit]

def digits (n : ℕ) := binary n (n.log2+1)

/-- Binary literals are self-contained, including the zero literal. -/
theorem digits_value (n : ℕ) : asNat (digits n) = n := by
  rw [digits,binary_value,Nat.mod_eq_of_lt Nat.lt_log2_self]

def number : Script ℕ := usingScript (many bit) digits asNat digits_value

/-- A numeric literal uses exactly twice the binary length
plus one delimiter bit in the rule text. -/
theorem number_size (n : ℕ) : (number.write n).length = 2*(n.log2+1)+1 := by
  have a (b : Bits) : (writeMany bit b).length = 2*b.length+1 := by
    induction b with
    | nil => rfl
    | cons x xs ih =>
      simp only [writeMany,List.length_cons,List.length_append,ih]
      change 1+(2*xs.length+1)+1 = _
      omega
  change (writeMany bit (digits n)).length = _
  rw [a,digits,binary,List.length_ofFn]

def integer : Script ℤ := usingScript (pair bit number)
  (fun z => (decide (z < 0),z.natAbs)) (fun p => if p.1 then -(p.2:ℤ) else p.2)
  (by
    intro b
    by_cases e : b < 0
    · simp [e,abs_of_neg e]
    · simp [e,abs_of_nonneg (le_of_not_gt e)])

end
end Gacs.Paper.Nine
