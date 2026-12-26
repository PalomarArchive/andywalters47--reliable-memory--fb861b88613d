module

public import Gacs.Paper.Uniform.LiveRecoverStack

/-! §19.1. A four-error trial fits the sixteen upper scratch cells with slack, including its inverse, locator and correction for one column. Both singular and nonsingular solves have the same duration. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

open Tree.Expr

def expansion : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + (n+1) * (expansion n + 3)

theorem detBill {a : Table n} (p : ∀ i j, Bill (a i j) 1 1) :
    Bill (det a) (expansion n) (n+2) := by
  induction n with
  | zero => exact (loadBill .unit).expand le_rfl (by decide)
  | succ n ih =>
    rw [det,expansion]
    apply totalBill
    intro j
    have sub := ih (a:=fun i k => a i.succ (j.succAbove k)) (fun _ _ => p _ _)
    exact ((p 0 j).pair sub true).expand (by omega) (by omega)

theorem entryBill (i j : Fin n) : Bill (entry n i j) 1 1 := loadBill _

theorem invBill (h : n ≤ 4) (i j : Fin n) : Bill (invAt n i j) 320 7 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have full := detBill (a:=entry (n+1)) entryBill
    have sub := detBill
      (a:=fun (u v : Fin n) => entry (n+1) (j.succAbove u) (i.succAbove v))
      (fun _ _ => entryBill _ _)
    have c : expansion (n+1) ≤ 257 ∧ expansion n ≤ 61 := by
      have q : n ≤ 3 := by omega
      interval_cases n <;> decide
    exact (full.inv.pair sub true).expand (by omega) (by omega)

theorem rootBill (h : n ≤ 4) (i : Fin n) : Bill (root n i) 1300 9 := by
  have f := totalBill (fun j => (invBill h i j).pair (loadBill (.box (moment (j.val+n)))) true)
  exact f.expand (by omega) (by decide)

theorem shortPower (h : n ≤ 4) (i : Fin n) : Bill (power i.val) 7 4 :=
  (powerBill _).expand (by omega) (by omega)

theorem locBill (h : n ≤ 4) : Bill (loc n) 5250 12 := by
  have f := totalBill (fun i => (rootBill h i).pair (shortPower h i) true)
  exact (f.pair (powerBill n) false).expand (by omega) (by omega)

theorem scaleBill (h : n ≤ 4) : Bill (scale n) 5400 10 := by
  have row (j : Fin n) := totalBill (fun i => (shortPower h i).pair (invBill h i j) true)
  have p (j : Fin n) := (row j).expand (a:=1320) (b:=8) (by omega) (by decide)
  have v := totalBill (fun j => (p j).pair (shortPower h j) true)
  exact ((loadBill .atPoint).pair v true).inv.expand (by omega) (by decide)

theorem guessBill (h : n ≤ 4) : Bill (guess n) 16000 14 :=
  ((loadBill (.box received)).pair ((locBill h).indicate.pair (scaleBill h) true) false).expand
    (by decide) (by decide)

theorem factorBill (k : Register) (h : j < 8) : Bill (factor k j) 20 9 :=
  ((loadBill (.box k)).pair (powerBill (j+1)) true).expand (by omega) (by omega)

theorem inspectBill : Bill inspect 8 2 :=
  (loadBill (.box passed)).pair (loadBill (.box pending)).indicate true

theorem pickBill : Bill pick 7 2 :=
  (loadBill (.box contender)).pair
    ((loadBill (.box passed)).pair
      ((loadBill (.box contender)).pair (loadBill (.box proposed)) false) true) false

end Gacs.Paper.Uniform.Live.Recover.Tree

