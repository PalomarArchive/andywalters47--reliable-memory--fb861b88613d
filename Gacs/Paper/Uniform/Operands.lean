module

public import Gacs.Paper.Uniform.Branch

/-! I → §9.14. The raw input track supplies the first register.
Popping and pushing are charged shifts. A pop requires a bound
on the high bit since a physical pass cannot read beyond the wall. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine
variable {A B C D : Type} [Layout A] [Layout B] [Layout C] [Layout D]
variable {m n k : ℕ} {p : Bits} {x : A} {y : B} {z : C} {b c : Bool}
variable {f : Process A B} {g : Process A C}

def save (f : Process A B) : Process A (B × A) :=
  (f.retain A).fromPort (fun u => (u,u))

theorem Run.save (h : f.Run m p x n y b) :
    f.save.Run m p x n (y,x) b :=
  (h.retain x).fromPort _ (fun _ => rfl)

/-- Pair two computations reading the identical original operand. -/
def zip (f : Process A B) (g : Process A C) : Process A (B × C) :=
  (f.save.seq ((g.retain B).fromPort (fun u => (u.2,u.1)))).port (fun u => (u.2,u.1))

theorem Run.zip (h : f.Run m p x n y b) (l : g.Run m p x k z c) :
    (f.zip g).Run m p x (n+1+k) (y,z) c := by
  have r : ((g.retain B).fromPort (A := B × A) (fun u : Col B × Col A => (u.2,u.1))).Run
      m p (y,x) k (z,y) c :=
    (l.retain y).fromPort _ (fun _ => rfl)
  exact (h.save.seq r).port _ (fun _ => rfl)

def unary (u : Bank.Code Unit) : Process ℕ ℕ :=
  ⟨Bank.Column Unit,inferInstance,fun _ => false,fun y _ => y,fun y => y (),u⟩

theorem unary_run {u : Bank.Code Unit} {a v : ℕ} (e : Bank.Executes u m p (fun _ => a)
    n (Function.update (fun _ => a) () v) b) :
    (unary u).Run m p a n v b := by
  refine ⟨n,_,le_rfl,e,?_⟩
  intro i
  change (Function.update (fun _ => a) () v ()).testBit i = v.testBit i
  rw [Function.update_self]

/-- A bit is zero in all but column 0. -/
def bit (a : Bool) : Process A ℕ :=
  (unary (Bank.set () a)).fromPort (fun _ => false)

theorem bit_run (a : Bool) (h : 0 < m) (x : A) :
    (bit a).Run m p x 1 a.toNat false := by
  have u : (unary (Bank.set () a)).Run m p (0:ℕ) 1 a.toNat false :=
    unary_run (Bank.set_value _ _ h)
  apply u.fromPort
  intro i; change false = Nat.testBit 0 i; simp

def input : Process Unit ℕ :=
  (unary (Bank.input ())).fromPort (fun _ => false)

theorem input_run (p : Bits) : input.Run m p () 1 (asNat p) false := by
  have u : (unary (Bank.input ())).Run m p (0:ℕ) 1 (asNat p) false :=
    unary_run (Bank.input_value _)
  apply u.fromPort
  intro i; change false = Nat.testBit 0 i; simp

def pop := unary (Bank.pop () ())
def push (a : Bool) := unary (Bank.push () () a)

theorem pop_run (a : ℕ) (h : a < 2^m) : pop.Run m p a 1 (a/2) (a.testBit 0) :=
  unary_run (Bank.pop_value _ _ h)

theorem push_run (a : ℕ) (b : Bool) :
    (push b).Run m p a 1 (2*a+b.toNat) ((2*a+b.toNat).testBit m) :=
  unary_run (Bank.push_value _ _ _)

/-- One bit of the input becomes the flag. There is no sentinel
bit at the end of the concatenated three raw words. -/
theorem cons_value (b : Bool) (s : Bits) : asNat (b::s) = 2*asNat s + b.toNat := by
  unfold asNat
  rw [Nat.ofBits_succ]
  rfl

theorem word_fits (s : Bits) (u : s.length ≤ m) : asNat s < 2^m :=
  (Nat.ofBits_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) u)

theorem next_bit (b : Bool) (s : Bits) (h : (b::s).length ≤ m) :
    pop.Run m p (asNat (b::s)) 1 (asNat s) b := by
  have t := pop_run (p := p) _ (word_fits _ h)
  have l : asNat (b::s)/2 = asNat s := by rw [cons_value]; have := Bool.toNat_le b; omega
  have k : (asNat (b::s)).testBit 0 = b := by
    rw [cons_value,Nat.testBit_eq_decide_div_mod_eq]; cases b <;> simp
  rwa [l,k] at t

theorem zero (x : A) (h : 0 < m) : (bit false).Run m p x 1 0 false := bit_run _ h x
theorem one (x : A) (h : 0 < m) : (bit true).Run m p x 1 1 false := bit_run _ h x

end Gacs.Paper.Uniform.Process
