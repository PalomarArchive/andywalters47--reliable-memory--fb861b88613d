module

public import Gacs.Paper.Uniform.Arithmetic
public import Gacs.Paper.Uniform.LiveParityFit
public import Gacs.Paper.Uniform.LiveRecoverPass

/-! §19.5 normalization. One timed pulse list per digit comparison. Source digits are obtained by the same two physical scans as the existing encoder. Extra high zero tests an exclusive power-of-two upper bound. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

def stagesOf (cost : ℕ) (f : ℕ → Job) : Job := fun t => f (t / cost) (t % cost)
def instant (t cost r : ℕ) := t + r*cost

theorem part {f : ℕ → Job} (p : Plays H x t (n*m) (stagesOf m f))
    (h : r < n) : Plays H x (instant t m r) m (f r) := by
  apply p.block (u:=r*m)
  · rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  intro z c
  have pos : 0 < m := by omega
  rw [stagesOf,Nat.mul_comm r,Nat.mul_add_div pos,Nat.div_eq_of_lt c,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt c]

theorem plusOne (t m r : ℕ) : instant t m (r+1) = instant t m r + m := by
  rw [instant,instant,Nat.succ_mul,Nat.add_assoc]

def checkTime (H : ℕ) := Parity.scans H + 5

/-- 96 holds the solved low symbols. Registers 87,90 and 91 are
free between the arithmetic solver and the next complement encoding. -/
def rawSlot := 96
def save := 87
def ceiling := 90
def inverseSlot := 91

def cycle (n bound r k z : ℕ) : Orders :=
  if z = 0 then write save (.fill true)
  else if z = 1 then write ceiling (.fill (bound.testBit r))
  else if z = 2 then write inverseSlot (if r < n then .xor (none,result) (none,save)
      else .fill true)
  else if z = 3 then write save (.vote (none,inverseSlot) (none,ceiling) (none,k))
  else write k (.copy (none,save))

def pulse (H start n bound k r : ℕ) : Job := fun z i =>
  if z < Parity.scans H then normalize H rawSlot (fun _ => start+r) z i
  else cycle n bound r k (z-Parity.scans H)

theorem compared (a b i : ℕ) :
    majority (!a.testBit i) (b.testBit i) (Process.borrow a b i) =
      Process.borrow a b (i+1) := by
  have t (x y z : Bool) : majority (!x) y z = (Process.test z x y).1 := by
    cases x <;> cases y <;> cases z <;> decide
  rw [t,Process.compared]

theorem finish {b : ℕ} (w : Line) (u : b ≤ 2^n) (bound : n ≤ H) :
    Process.borrow (amount w i n) b (H+1) = decide (amount w i n < b) := by
  have e : 2^n < (2:ℕ)^(H+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le bound)
  have h : amount w i n < 2^n := Nat.ofBits_lt_two_pow _
  rw [Process.borrow,Nat.mod_eq_of_lt (h.trans e),Nat.mod_eq_of_lt (u.trans_lt e)]

end Gacs.Paper.Uniform.Live.Recover.Test

