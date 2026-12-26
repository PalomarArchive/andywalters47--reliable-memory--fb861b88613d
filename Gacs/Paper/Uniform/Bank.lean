module

public import Gacs.Paper.Uniform.Machine

/-! I → 9.2, binary register fields in the elementary interpreter.
The register index is fixed by the rule template. Values are stored
one bit per position of the physical tape. Every primitive below
costs one pass in each direction of the same strip. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Bank
open Nine
variable {ι : Type} [DecidableEq ι]

abbrev File (ι : Type) := ι → ℕ
abbrev Column (ι : Type) := ι → Bool
abbrev Code (ι : Type) := Flow (Column ι)

def bitsAt (a : File ι) (k : ℕ) : Column ι := fun i => (a i).testBit k

abbrev Executes (f : Code ι) (m : ℕ) (p : Bits) (w : File ι) (n : ℕ)
    (v : File ι) (b : Bool) :=
  f.runs m p (bitsAt w) n (bitsAt v) b

/-- One output register, one travelling bit, all other columns preserved. -/
def unit (dst : ι) (back start : Bool)
    (f : Bool → Letter → Column ι → Bool × Bool) : Code ι :=
  Flow.single ⟨back,start,fun b l w => ⟨(f b l w).1,
    Function.update w dst (f b l w).2,.star⟩⟩

variable {p : Bits} {m i : ℕ} {a : File ι} {dst src : ι}

theorem write (x : ι) (d : Bool) (c : ℕ → Bool)
    (f : Bool → Letter → Column ι → Bool × Bool) (n : ℕ)
    (h : ∀ k < m, let j := Scan.bitPos m d k
      f (c k) (Scan.sourceAt p ((j:ℤ)+1)) (bitsAt a j) =
        (c (k+1),n.testBit j)) :
    Executes (unit x d (c 0) f) m p a 1 (Function.update a x n) (c m) := by
  apply Flow.atom
  refine ⟨c,rfl,rfl,fun k v => ?_⟩
  let j := Scan.bitPos m d k
  dsimp only
  rw [h k v]
  congr 1
  funext l
  by_cases e : l = x
  · subst l
    simp [bitsAt]
  simp [Function.update_of_ne e,bitsAt]

def set (dst : ι) (bit : Bool) : Code ι :=
  unit dst false bit (fun c _ _ => (false,c))

/-- A single initial carry writes zero or one. -/
theorem set_value (dst : ι) (b : Bool) (h : 0 < m) :
    Executes (set dst b) m p a 1 (Function.update a dst b.toNat) false := by
  let c := fun k : ℕ => if k = 0 then b else false
  have l : c m = false := ite_eq_right h.ne'
  rw [← l]
  apply write dst false c (fun r _ _ => (false,r))
  intro k _
  cases k with
  | zero => cases b <;> simp [Scan.bitPos,c]
  | succ k =>
    have v : b.toNat < 2^(k+1) := (Bool.toNat_le b).trans_lt
      (Nat.one_lt_pow (by omega) (by decide))
    simp [Scan.bitPos,c,Nat.testBit_lt_two_pow v]

def move (dst src : ι) : Code ι :=
  unit dst false false (fun _ _ w => (false,w src))

theorem move_value (dst src : ι) :
    Executes (move dst src) m p a 1 (Function.update a dst (a src)) false :=
  write dst false (fun _ => false) (fun _ _ w => (false,w src)) _ (fun _ _ => rfl)

def input (dst : ι) : Code ι :=
  unit dst false false (fun _ l _ => (false,decide (l = .one)))

theorem input_bit (p : Bits) (k : ℕ) :
    decide (Scan.sourceAt p ((k:ℤ)+1) = .one) = (asNat p).testBit k := by
  simp only [Scan.sourceAt,add_sub_cancel_right,Int.toNat_natCast,Nine.letters,
    List.getElem?_map,asNat]
  by_cases h : k < p.length
  · rw [Nat.testBit_ofBits_lt _ _ h,List.getElem?_eq_getElem h]
    cases p[k] <;> rfl
  rw [Nat.testBit_ofBits_ge _ _ (le_of_not_gt h),List.getElem?_eq_none (le_of_not_gt h)]
  rfl

/-- The raw input is read directly, including My-rules and all
parameters. Padding stars become zero in the input register. -/
theorem input_value (dst : ι) :
    Executes (input dst) m p a 1 (Function.update a dst (asNat p)) false := by
  apply write dst false (fun _ => false) (fun _ l _ => (false,decide (l = .one)))
  intro k _
  exact congrArg (Prod.mk false) (input_bit p k)

def pop (dst src : ι) : Code ι :=
  unit dst true false (fun c _ w => (w src,c))

/-- A reverse visit drops bit zero, returning it as the final
carry. The high-end bound is necessary to obtain unsigned division. -/
theorem pop_value (dst src : ι) (h : a src < 2^m) :
    Executes (pop dst src) m p a 1 (Function.update a dst (a src / 2))
      ((a src).testBit 0) := by
  let c := fun k => (a src).testBit (m-k)
  have z : c 0 = false := Nat.testBit_lt_two_pow h
  have endbit : c m = (a src).testBit 0 := by simp [c]
  unfold pop
  rw [← z,← endbit]
  apply write
  intro k e
  have s : m-k = m-1-k+1 := by omega
  have t : m-(k+1) = m-1-k := by omega
  simp only [Scan.bitPos,ite_true,c,bitsAt,s,t,Nat.testBit_div_two]

def push (dst src : ι) (b : Bool) : Code ι :=
  unit dst false b (fun c _ w => (w src,c))

/-- One forward pass pushes a bit. Its carry is the discarded
high bit. The next consumer can check the value fits or use its
literal low m bits. -/
theorem push_value (dst src : ι) (b : Bool) :
    Executes (push dst src b) m p a 1 (Function.update a dst (2*a src+b.toNat))
      ((2*a src+b.toNat).testBit m) := by
  let c := fun k => (2*a src+b.toNat).testBit k
  have h : c 0 = b := by
    simp only [c,Nat.testBit_eq_decide_div_mod_eq]
    cases b <;> simp
  unfold push
  nth_rw 1 [← h]
  apply write dst false c (fun u _ w => (w src,u))
  intro k _
  simp only [Scan.bitPos, Bool.false_eq_true,ite_false,c,bitsAt]
  rw [Nat.testBit_add_one,show (2*a src+b.toNat)/2 = a src by
    have := Bool.toNat_le b; omega]

end Gacs.Paper.Uniform.Bank
