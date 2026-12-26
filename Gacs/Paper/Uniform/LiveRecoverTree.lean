module

public import Gacs.Paper.Uniform.LiveParityFit
public import Gacs.Paper.Codec.Decode

/-! §19.1. A fixed tree over the received local field word, moment registers and known column index. Register 87 and 90–107 are scratch outside the arithmetic cores. No input-dependent lookup or branch in the solution tree. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

abbrev Register := {k : ℕ // k = 87 ∨ 90 ≤ k ∧ k ≤ 107}
abbrev Bank (d : ℕ) := Register → RS.Wire.Row d

inductive Seed where
  | box (field : Register)
  | zero
  | unit
  | atPoint

def Seed.value (g : ℕ) (b : Bank d) : Seed → RS.Wire.Row d
  | .box f => b f
  | .zero => Wire.blank d
  | .unit => Wire.mark d 0
  | .atPoint => Wire.point d g

inductive Expr where
  | load (a : Seed)
  | join (prod : Bool) (l r : Expr)
  | inv (a : Expr)

namespace Expr

def eval (g : ℕ) (b : Bank d) : Expr → RS.Wire.Row d
  | .load a => a.value g b
  | .join pr l r =>
      if pr then Wire.mul (eval g b l) (eval g b r)
      else Wire.plus (eval g b l) (eval g b r)
  | .inv a => Wire.reciprocal (eval g b a)

def zero : Expr := .load .zero
def one : Expr := .load .unit
def x : Expr := .load .atPoint
def leaf (f : Register) : Expr := .load (.box f)
def plus := Expr.join false
def mul := Expr.join true

def fold {α : Type} (f : α → Expr) (xs : List α) := xs.foldr (fun i a => plus (f i) a) zero
def total (f : Fin n → Expr) := fold f (List.finRange n)

def power : ℕ → Expr
  | 0 => one
  | r+1 => mul (power r) x

variable (g : ℕ) (b : Bank d)
@[simp] theorem zero_eq : eval g b zero = Wire.blank d := rfl
@[simp] theorem one_eq : eval g b one = Wire.mark d 0 := rfl
@[simp] theorem point_eq : eval g b x = Wire.point d g := rfl
@[simp] theorem leaf_eq (f : Register) : eval g b (leaf f) = b f := rfl
@[simp] theorem plus_eq (e h : Expr) :
    eval g b (plus e h) = Wire.plus (eval g b e) (eval g b h) := rfl
@[simp] theorem mul_eq (e h : Expr) :
    eval g b (mul e h) = Wire.mul (eval g b e) (eval g b h) := rfl
@[simp] theorem inv_eq (e : Expr) : eval g b (.inv e) = Wire.reciprocal (eval g b e) := rfl

@[simp] theorem total_eq (f : Fin n → Expr) :
    eval g b (total f) = Wire.total fun i => eval g b (f i) := by
  unfold total fold Wire.total
  induction List.finRange n with
  | nil => rfl
  | cons _ _ h => simp only [List.foldr_cons,plus_eq,h]

@[simp] theorem power_eq (k : ℕ) : eval g b (power k) = Wire.power (Wire.point d g) k := by
  induction k with
  | zero => rfl
  | succ k h => rw [power,mul_eq,h,point_eq,Wire.power]

/-- The encoded indicator of a zero field element, including zero itself. -/
def indicator (c : Expr) := plus one (mul c (.inv c))

theorem indicator_eq (c : Expr) :
    Wire.value (eval g b (indicator c)) = if Wire.empty (eval g b c) then 1 else 0 := by
  rw [indicator,plus_eq,mul_eq,one_eq,inv_eq,
      Wire.value_plus,Wire.one,Wire.value_mul,Wire.value_reciprocal]
  split
  · rename_i z; rw [(Wire.empty_iff _).mp z,zero_mul,add_zero]
  rename_i h
  rw [mul_inv_cancel₀ (mt (Wire.empty_iff _).mpr h),Wire.self_add]

end Expr

end Gacs.Paper.Uniform.Live.Recover.Tree

