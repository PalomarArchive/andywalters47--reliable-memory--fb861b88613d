module

public import Gacs.Paper.Uniform.LiveRecoverCandidate

/-! §19.1. Right-first straight-line code for each local solve and its simultaneous stack and time bill. No field operation is priced as a single physical tick. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

inductive Op
  | load (k : ℕ) (a : Seed)
  | join (k : ℕ) (mul : Bool)
  | inv (k : ℕ)

namespace Expr

def emit (k : ℕ) : Expr → List Op
  | .load a => [.load k a]
  | .join f l r => emit k r ++ emit (k+1) l ++ [.join k f]
  | .inv a => emit k a ++ [.inv k]

def height : Expr → ℕ
  | .load _ => 1
  | .join _ l r => max (height l + 1) (height r)
  | .inv a => height a

def steps : Expr → ℕ
  | .load _ => 1
  | .join _ l r => steps l + steps r + 1
  | .inv a => steps a + 1

theorem charge (e : Expr) (k : ℕ) : (emit k e).length = steps e := by
  induction e generalizing k <;> simp only [emit,List.length_append,List.length_singleton,steps, *]
  omega

theorem positive (e : Expr) : 0 < height e := by
  induction e <;> simp only [height] <;> omega

def Bill (e : Expr) (n h : ℕ) := steps e ≤ n ∧ height e ≤ h

variable {e f : Expr} {N M h k a b : ℕ}
theorem Bill.expand (p : Bill e N h) (cost : N ≤ a) (stack : h ≤ b) :
    Bill e a b := ⟨p.1.trans cost,p.2.trans stack⟩

theorem loadBill (a : Seed) : Bill (.load a) 1 1 := ⟨le_rfl,le_rfl⟩

theorem Bill.pair (p : Bill e N h) (q : Bill f M k) (flag : Bool) :
    Bill (.join flag e f) (N+M+1) (max (h+1) k) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add p.1 q.1) 1,
   max_le_max (Nat.add_le_add_right p.2 1) q.2⟩

theorem Bill.inv (p : Bill e N h) : Bill (.inv e) (N+1) h :=
  ⟨Nat.add_le_add_right p.1 1,p.2⟩

theorem Bill.indicate (p : Bill e N h) : Bill (indicator e) (2*N+4) (h+1) := by
  have z := (positive e).trans_le p.2
  exact ((loadBill .unit).pair (p.pair p.inv true) false).expand (by omega) (by omega)

theorem totalBill {f : Fin n → Expr} (p : ∀ i, Bill (f i) N h) :
    Bill (total f) (1+n*(N+1)) (h+1) := by
  have every (l : List (Fin n)) : Bill (fold f l) (1+l.length*(N+1)) (h+1) := by
    induction l with
    | nil => exact (loadBill .zero).expand (by simp) (by omega)
    | cons a l ih =>
      exact ((p a).pair ih false).expand (by rw [List.length_cons,add_mul,one_mul];omega) (by omega)
  simpa only [total,List.length_finRange] using every (List.finRange n)

theorem powerBill (n : ℕ) : Bill (power n) (1+2*n) (1+n) := by
  induction n with
  | zero => exact loadBill .unit
  | succ n ih => exact (ih.pair (loadBill .atPoint) true).expand (by omega) (by omega)
end Expr

end Gacs.Paper.Uniform.Live.Recover.Tree

