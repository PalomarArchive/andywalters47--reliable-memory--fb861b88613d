module

public import Gacs.Paper.Uniform.Strings

/-! I → §9.6. Carry arithmetic and comparison on the same Work
columns as the decoder. No integer-valued operation is primitive.
A high carry is discarded only when the caller needs low bits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine
variable {A : Type} [Layout A]
variable {m : ℕ} {p : Bits}

def arithmetic (start : Bool) (f : Bool → Col A → Bool × Bool) : Process A ℕ :=
  ⟨Col A × Bool,inferInstance,(@Layout.blank A _,false),fun x => (x,false),Prod.snd,
   Flow.single ⟨false,start,fun b _ x => ⟨(f b x.1).1,(x.1,(f b x.1).2),.star⟩⟩⟩

theorem calculate (x : A) (n : ℕ) (c : ℕ → Bool) (f : Bool → Col A → Bool × Bool)
    (e : ∀ i, f (c i) (digit x i) = (c (i+1), n.testBit i)) :
    (arithmetic (c 0) f).Run m p x 1 n (c m) := by
  refine ⟨1,fun i => (digit x i,n.testBit i),le_rfl,
    Flow.atom ⟨c,rfl,rfl,fun k _ => ?_⟩,fun _ => rfl⟩
  simp only [Function.comp_apply,arithmetic,Scan.bitPos,Bool.false_eq_true,ite_false,e]

/-- One full adder per column in order from low to high. -/
def full (b x y : Bool) :=
  let n := b.toNat + x.toNat + y.toNat
  (decide (2 ≤ n),decide (n % 2 = 1))

def carry (x y i : ℕ) := decide (x/2^i + y/2^i < (x+y)/2^i)

private theorem decToNat (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by by_cases h : p <;> simp [h]

theorem carried (x y k : ℕ) :
    full (carry x y k) (x.testBit k) (y.testBit k) =
      (carry x y (k+1),(x+y).testBit k) := by
  have h : x/2^k + y/2^k ≤ (x+y)/2^k := Nat.div_add_div_le_add_div
  have g := Nat.add_div_le_div_add_div_add_one x y (2^k)
  simp only [full,carry,Nat.testBit_eq_decide_div_mod_eq,pow_succ,← Nat.div_div_eq_div_mul,
    decToNat,Prod.mk.injEq,decide_eq_decide]
  split_ifs <;> constructor <;> constructor <;> intro <;> (first | contradiction | omega)

@[simp] theorem carry_zero (x y : ℕ) : carry x y 0 = false := by simp [carry]

def plus : Process (ℕ × ℕ) ℕ := arithmetic false (fun b (x : Bool × Bool) => full b x.1 x.2)

theorem plus_run (x y : ℕ) : plus.Run m p (x,y) 1 (x+y) (carry x y m) := by
  have l := calculate (m := m) (p := p) (x,y) (x+y) (carry x y)
    (fun b (x : Bool × Bool) => full b x.1 x.2) (carried x y)
  rw [carry_zero] at l; exact l

/-- At each column with distinct bits, the higher bit decides
which operand is smaller. The outgoing borrow is the test. -/
def diff (b x y : Bool) := (if x = y then b else y, xor (xor b x) y)

def minusBit : Process (ℕ × ℕ) ℕ := arithmetic false (fun b (x : Bool × Bool) => diff b x.1 x.2)

private theorem inverse (b x y : Bool) : diff b (full b x y).2 y = ((full b x y).1,x) := by
  cases b <;> cases x <;> cases y <;> decide

theorem minus_run (x y : ℕ) (h : y ≤ x) : minusBit.Run m p (x,y) 1 (x-y)
    (carry (x-y) y m) := by
  have l := calculate (m := m) (p := p) (x,y) (x-y) (carry (x-y) y)
    (fun b (x : Bool × Bool) => diff b x.1 x.2) (fun i => by
      have e := inverse (carry (x-y) y i) ((x-y).testBit i) (y.testBit i)
      rw [carried,Nat.sub_add_cancel h] at e
      exact e)
  rw [carry_zero] at l; exact l

def test (b x y : Bool) := ((diff b x y).1,false)

def less : Process (ℕ × ℕ) ℕ := arithmetic false (fun b (x : Bool × Bool) => test b x.1 x.2)

def borrow (x y k : ℕ) := decide (x%2^k < y%2^k)

theorem compared (x y k : ℕ) :
    test (borrow x y k) (x.testBit k) (y.testBit k) = (borrow x y (k+1),Nat.testBit 0 k) := by
  have px : 0 < 2^k := pow_pos (by decide) _
  have a := Nat.mod_lt x px
  have d := Nat.mod_lt y px
  have b : x/2^k%2 = 0 ∨ x/2^k%2 = 1 := by omega
  have c : y/2^k%2 = 0 ∨ y/2^k%2 = 1 := by omega
  simp only [test,diff,borrow,Nat.testBit_eq_decide_div_mod_eq,Nat.mod_pow_succ]
  rcases b with b|b <;> rcases c with c|c <;> simp [b,c] <;> omega

theorem less_run (x y : ℕ) (hx : x < 2^m) (hy : y < 2^m) :
    less.Run m p (x,y) 1 0 (decide (x < y)) := by
  have l := calculate (m := m) (p := p) (x,y) 0 (borrow x y)
    (fun b (x : Bool × Bool) => test b x.1 x.2) (compared x y)
  have z : borrow x y 0 = false := by simp [borrow,Nat.mod_one]
  have e : borrow x y m = decide (x < y) := by simp [borrow,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  rw [z,e] at l; exact l

end Gacs.Paper.Uniform.Process
