module

public import Gacs.Paper.Uniform.LiveRecoverTree

/-! §19.1. Expand the fixed-size local moment inverse and root computation into field operations and constant register references. At t = 4 every operand is one of the eight measured moments. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

open Tree.Expr

def moment (k : ℕ) : Register := ⟨99+k%8, Or.inr (by omega)⟩
def entry (r : ℕ) (i j : Fin r) := leaf (moment (i.val+j.val))
abbrev Table (n : ℕ) := Fin n → Fin n → Expr

def det : {n : ℕ} → Table n → Expr
  | 0, _ => one
  | n+1, a => total fun j : Fin (n+1) =>
      mul (a 0 j) (det (n:=n) fun u v => a u.succ (j.succAbove v))

def minor : {n : ℕ} → Table n → Fin n → Fin n → Expr
  | 0, _, i, _ => i.elim0
  | n+1, a, i, j => det (n:=n) fun u v => a (j.succAbove u) (i.succAbove v)

def invAt (r : ℕ) (i j : Fin r) :=
  mul (.inv (det (entry r))) (minor (entry r) i j)

def root (r : ℕ) (i : Fin r) :=
  total fun j : Fin r => mul (invAt r i j) (leaf (moment (j.val+r)))

def loc (r : ℕ) :=
  plus (total fun i : Fin r => mul (root r i) (power i.val)) (power r)

def scale (r : ℕ) : Expr :=
  .inv (mul x (total fun j : Fin r =>
    mul (total fun i : Fin r => mul (power i.val) (invAt r i j)) (power j.val)))

variable (g : ℕ) (b : Bank d)
theorem det_eq (a : Table n) :
    eval g b (det a) = Wire.determinant (fun i j => eval g b (a i j)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [det,Wire.determinant,Wire.cache_id,total_eq]
    simp only [mul_eq,ih]

theorem minor_eq (a : Table n) (i j : Fin n) :
    eval g b (minor a i j) = Wire.cofactor (fun u v => eval g b (a u v)) i j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact det_eq g b _

def Reports (b : Bank d) (u : ℕ → RS.Wire.Row d) :=
  ∀ k < 8, b (moment k) = u k

variable {g b} {u : ℕ → RS.Wire.Row d} {r : ℕ}
theorem Reports.entries (p : Reports b u) (bound : r ≤ 4) (g : ℕ) :
    (fun i j => eval g b (entry r i j)) = Wire.square r u := by
  funext i j
  exact p _ (by omega)

theorem Reports.inverse (p : Reports b u) (bound : r ≤ 4) (g : ℕ) (i j : Fin r) :
    eval g b (invAt r i j) = (Wire.solve r u).inv i j := by
  rw [invAt,mul_eq,inv_eq,det_eq,minor_eq,p.entries bound g]
  simp [Wire.solve,Wire.inverse]

theorem Reports.roots (p : Reports b u) (bound : r ≤ 4) (g : ℕ) (i : Fin r) :
    eval g b (root r i) = (Wire.solve r u).roots i := by
  rw [root,total_eq]
  change _ = Wire.applyTo (Wire.solve r u).inv (fun i : Fin r => u (i.val+r)) i
  rw [Wire.applyTo,Wire.table_id,Wire.cache_id]
  congr 1;funext j
  rw [mul_eq,p.inverse bound,leaf_eq,p _ (by omega)]

theorem Reports.locates (p : Reports b u) (bound : r ≤ 4) (g : ℕ) :
    eval g b (loc r) = Wire.locator (Wire.solve r u) (Wire.point d g) := by
  simp only [loc,plus_eq,total_eq,mul_eq,p.roots bound,power_eq,Wire.locator]

theorem Reports.scale_eq (p : Reports b u) (bound : r ≤ 4) (g : ℕ) :
    eval g b (scale r) = Wire.gain (Wire.solve r u) (Wire.point d g) := by
  simp only [scale,inv_eq,total_eq,mul_eq,p.inverse bound,power_eq,point_eq,
    Wire.gain,Wire.table_id,Wire.cache_id]

end Gacs.Paper.Uniform.Live.Recover.Tree

