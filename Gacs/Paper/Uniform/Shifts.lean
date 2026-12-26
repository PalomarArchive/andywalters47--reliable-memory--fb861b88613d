module

public import Gacs.Paper.Uniform.Repeat

/-! I → §§9.5–9.6. The count is given in binary. These routines
move one place per iteration, with a separate round trip for each
decrement, test and transfer of operands. Widths and offsets are
therefore exposed in the costs, including zero-length fields. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine
variable {m : ℕ} {p : Bits}

theorem counter {k : ℕ} (h : k ≤ m) : k < 2^m := h.trans_lt Nat.lt_two_pow_self

def drop := pop.iterate
def shift := (push false).iterate

private theorem right (k x : ℕ) (h : k < 2^m) (e : x < 2^m) :
    pop.Rounds m p k x (12*k+6) (x >>> k) := by
  induction k generalizing x with
  | zero => simpa using (empty (m := m) (p := p) pop x)
  | succ k ih =>
    have r := step (pop_run x e) h (ih (x/2) (by omega) (by omega))
    simpa only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_succ',
      show 12*(k+1)+6 = 1+11+(12*k+6) by omega] using r

/-- Drop exactly k low bits, zero-filling from the right wall. -/
theorem drop_run (k x : ℕ) (h : k < 2^m) (e : x < 2^m) :
    drop.Run m p (k,x) (12*k+6) (x >>> k) false := (right _ _ h e).result

private theorem left (k x : ℕ) (h : k < 2^m) :
    (push false).Rounds m p k x (12*k+6) (x <<< k) := by
  induction k generalizing x with
  | zero => simpa using (empty (m := m) (p := p) (push false) x)
  | succ k ih =>
    have r := step (push_run x false) h (ih _ (by omega))
    rw [show 12*(k+1)+6 = 1+11+(12*k+6) by omega]
    rw [Nat.shiftLeft_eq,show x*2^(k+1) = (2*x+false.toNat)*2^k by
      simp only [Bool.toNat_false,pow_succ]; ring,← Nat.shiftLeft_eq]
    exact r

/-- Shift towards high columns. Higher discarded bits are never
used by this routine. -/
theorem shift_run (k x : ℕ) (h : k < 2^m) :
    shift.Run m p (k,x) (12*k+6) (x <<< k) false := (left _ _ h).result

private theorem ones (k x : ℕ) (h : k < 2^m) :
    (push true).Rounds m p k x (12*k+6) ((x+1)*2^k-1) := by
  induction k generalizing x with
  | zero => simpa using (empty (m := m) (p := p) (push true) x)
  | succ k ih =>
    have r := step (push_run x true) h (ih _ (by omega))
    rw [show 12*(k+1)+6 = 1+11+(12*k+6) by omega,
      show (x+1)*2^(k+1) = (2*x+true.toNat+1)*2^k by
        simp only [Bool.toNat_true,pow_succ]; ring]
    exact r

def mask : Process ℕ ℕ :=
  (push true).iterate.fromPort (fun k => (k,false))

theorem mask_run (k : ℕ) (h : k < 2^m) :
    mask.Run m p k (12*k+6) (2^k-1) false := by
  have z := (ones (p := p) k 0 h).result
  rw [zero_add,one_mul] at z
  apply z.fromPort
  intro i; change (_,false) = (_,Nat.testBit 0 i); simp

def take : Process (ℕ × ℕ) ℕ :=
  (mask.retain ℕ).port (fun z => z.2 && z.1)

theorem take_low (k x : ℕ) (h : k < 2^m) :
    take.Run m p (k,x) (12*k+6) (x % 2^k) false := by
  apply ((mask_run k h).retain x).port
  intro i
  change (x.testBit i && (2^k-1).testBit i) = (x % 2^k).testBit i
  rw [Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,Bool.and_comm]

/-- A register containing a bit string is identified even at
positions where its high bits are zero. -/
theorem bit_value (s : Bits) (i : ℕ) :
    (asNat s).testBit i = bitAt s i := by
  unfold asNat bitAt
  by_cases h : i < s.length
  · rw [Nat.testBit_ofBits_lt _ _ h,List.getElem?_eq_getElem h]
    rfl
  rw [Nat.testBit_ofBits_ge _ _ (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem drop_value (s : Bits) (k : ℕ) : asNat (s.drop k) = asNat s >>> k := by
  apply Nat.eq_of_testBit_eq
  intro i; rw [Nat.testBit_shiftRight,bit_value,bit_value,bitAt,List.getElem?_drop]; rfl

theorem take_value (s : Bits) (k : ℕ) : asNat (s.take k) = asNat s % 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,bit_value,bit_value,bitAt,List.getElem?_take]
  by_cases h : i < k <;> simp [h,bitAt]

theorem after (s t : Bits) (h : (s ++ t).length ≤ m) :
    drop.Run m p (s.length,asNat (s ++ t)) (12*s.length+6) (asNat t) false := by
  have l := drop_run (p := p) s.length _ (counter (by rw [List.length_append] at h; omega))
    (word_fits _ h)
  rw [← drop_value,List.drop_left] at l
  exact l

theorem before (s t : Bits) (h : s.length ≤ m) :
    take.Run m p (s.length,asNat (s ++ t)) (12*s.length+6) (asNat s) false := by
  have l := take_low (p := p) s.length (asNat (s ++ t)) (counter h)
  rw [← take_value,List.take_left] at l
  exact l

end Gacs.Paper.Uniform.Process
