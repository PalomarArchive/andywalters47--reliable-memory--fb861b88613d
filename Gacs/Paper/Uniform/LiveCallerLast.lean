module

public import Gacs.Paper.Uniform.LiveCallerTally

/-! §19.1. The systematic bit is written at the first pulse. A check bit is written by the last action of its own check row. Neither pulse presumes a preloaded output. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun
open Systematic.ReadBack Twenty
variable {w : Visit} {n k t r : ℕ}
namespace Last

def tick (a : Parity.Shape) (i : ℕ) (b : Bool) :=
  if b then a.loadCost+(a.target i+1)*a.checkCost else 0

def source (a : Parity.Shape) (b : Bool) := if b then Parity.result else a.src
def sink (a : Parity.Shape) (lo : ℕ) (b : Bool) := if b then a.dst else lo

variable (a : Parity.Shape) (i lo : ℕ) (b : Bool)

theorem limit (ok : b = true → a.target i < 8) : tick a i b < a.duration := by
  unfold tick Shape.duration Shape.length
  split
  next h =>
    have := Nat.mul_le_mul_right a.checkCost (show a.target i+1 ≤ 8 from ok h)
    omega
  omega

theorem output :
    a.phase lo (tick a i b) i = write (sink a lo b) (.copy (none,source a b)) := by
  cases b with
  | false => rfl
  | true =>
    have c : 0 < a.checkCost := by unfold Shape.checkCost Shape.sendCost;omega
    let z := a.target i
    let t := a.loadCost+(z+1)*a.checkCost
    have ht : a.loadCost < t := by unfold t; rw [Nat.succ_mul]; omega
    have time : t-1-a.loadCost = z*a.checkCost+(a.checkCost-1) := by
      unfold t;rw [Nat.succ_mul];omega
    have q : (t-1-a.loadCost)/a.checkCost = z :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul];omega)
    have rem : (t-1-a.loadCost)%a.checkCost = a.checkCost-1 := by
      rw [time,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    change a.phase lo t i = write a.dst (.copy (none,Parity.result))
    unfold Shape.phase thenJob Shape.program Shape.stage
    rw [ite_eq_right (by omega : ¬t < 1),thenJob,ite_eq_right (by omega : ¬ t-1 < a.loadCost)]
    rw [q,rem]
    unfold Shape.row Shape.send thenJob Shape.unload
    have u : a.checkCost-1 = a.valueCost + Parity.scans a.N := by
      unfold Shape.checkCost Shape.sendCost;omega
    split_ifs <;> first | rfl | contradiction | omega

theorem silent (u : a.Slots lo) (later : tick a i b < t) (h : t < a.duration) :
    (a.phase lo t i).action (sink a lo b) = .keep := by
  have l : ¬ t < 1 := by omega
  rw [Shape.phase,thenJob,ite_eq_right l]
  cases b with
  | false =>
    exact Shape.off u.output (.inl u.high) _ (by unfold Shape.duration at h;omega)
  | true =>
    change a.loadCost+(a.target i+1)*a.checkCost < t at later
    rw [Shape.program,thenJob,ite_eq_right (by omega : ¬ t-1 < a.loadCost)]
    have c : 0 < a.checkCost := by unfold Shape.checkCost Shape.sendCost;omega
    have p : a.target i+1 ≤ (t-1-a.loadCost)/a.checkCost :=
      (Nat.le_div_iff_mul_le c).mpr (by omega)
    exact Shape.untouched u.safe.1 u.safe.2.2 (Or.inr (Nat.ne_of_lt p)) _

end Last

end
end Gacs.Paper.Uniform.Live.Caller

