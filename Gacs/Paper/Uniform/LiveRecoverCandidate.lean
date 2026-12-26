module

public import Gacs.Paper.Uniform.LiveRecoverSolve

/-! §19.1. One local trial, eight residual tests and priority selection. The accepted candidate is exactly the reader’s first passing trial. Failure of all tests returns the received systematic data. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

open Tree.Expr

def received : Register := ⟨97,by decide⟩
def proposed : Register := ⟨96,by decide⟩
def contender : Register := ⟨98,by decide⟩
def pending : Register := ⟨91,by decide⟩
def passed : Register := ⟨90,by decide⟩

def guess (r : ℕ) := plus (leaf received) (mul (indicator (loc r)) (scale r))
def factor (k : Register) (j : ℕ) := mul (leaf k) (power (j+1))
def inspect := mul (leaf passed) (indicator (leaf pending))

def pick := plus (leaf contender)
  (mul (leaf passed) (plus (leaf contender) (leaf proposed)))

variable {b : Bank d} {r g : ℕ} {u : ℕ → Wire.Row d} {y : Fin n → Wire.Row d}
theorem Reports.guess_eq (p : Reports b u) (bound : r ≤ 4)
    {i : Fin n} (old : b received = y i) :
    eval i.val b (guess r) = Wire.trial r u y i := by
  rw [guess,plus_eq,leaf_eq,old,Wire.trial,Wire.table_id,Wire.fixAt]
  apply Wire.injective d
  rw [Wire.value_plus,mul_eq,Wire.value_mul,indicator_eq,p.locates bound,p.scale_eq bound]
  split
  · rw [one_mul,Wire.cache_id,Wire.value_plus]
  rw [zero_mul,add_zero]

theorem factor_eq (k : Register) (j : ℕ) (g : ℕ) (b : Bank d) :
    eval g b (factor k j) = Wire.mul (b k) (Wire.power (Wire.point d g) (j+1)) := by
  rw [factor,mul_eq,leaf_eq,power_eq]

def Flag (b : Bank d) (ok : Bool) :=
  Wire.value (b passed) = if ok then 1 else 0

theorem inspect_eq {ok : Bool} (a : Flag b ok) (g : ℕ) :
    Wire.value (eval g b inspect) =
      if ok && Wire.empty (b pending) then 1 else 0 := by
  rw [inspect,mul_eq,Wire.value_mul,indicator_eq,leaf_eq,leaf_eq,a]
  cases ok <;> cases Wire.empty (b pending) <;> simp

theorem selected {ok : Bool} (a : Flag b ok) (g : ℕ) :
    eval g b pick = if ok then b proposed else b contender := by
  apply Wire.injective d
  unfold Flag at a
  simp only [pick,plus_eq,leaf_eq,mul_eq,Wire.value_plus,Wire.value_mul,a]
  cases ok <;> simp [← add_assoc,Wire.self_add]

theorem chosen {i : Fin n} {rs : List ℕ}
    (a : Flag b (Wire.clear 4 (Wire.trial r u y)))
    (h : b proposed = Wire.trial r u y i)
    (prev : b contender = Wire.first 4 y u rs i) :
    eval i.val b pick = Wire.first 4 y u (r::rs) i := by
  rw [selected a,h,prev,Wire.first]
  split <;> rfl

end Gacs.Paper.Uniform.Live.Recover.Tree

