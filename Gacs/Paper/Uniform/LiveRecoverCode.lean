module

public import Gacs.Paper.Uniform.LiveRecoverPower

/-! §19.1. The fixed list preserves every operand in the input bank and every live stack register below the subexpression. This is needed for the right operand while its left sibling runs. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

variable {g z : ℕ} {x : Trace} {u : Expr}
open Test.Album

theorem charged (w : ℕ) : 0 < Parity.charge w :=
  Op.paid (.load 0 .unit) w

abbrev schedule (w g : ℕ) := play (Parity.charge w) (Op.run w g)
abbrev Performs (d g : ℕ) (x : Trace) (t : ℕ) :=
  Reads (RS.width d) x t (Parity.charge (RS.width d)) (Op.run (RS.width d) g)

def cutOff (d k t : ℕ) (a : Expr) :=
  t+(a.emit k).length*Parity.charge (RS.width d)

theorem Expr.floor {o : Op} (p : o ∈ u.emit k) : k ≤ o.dst := by
  induction u generalizing k with
  | load a =>
    rw [emit,List.mem_singleton] at p
    subst o;exact le_rfl
  | inv a ih =>
    rw [emit,List.mem_append,List.mem_singleton] at p
    rcases p with h|rfl
    · exact ih h
    exact le_rfl
  | join f l r il ir =>
    rw [emit,List.mem_append,List.mem_append,List.mem_singleton] at p
    rcases p with (h|h)|rfl
    · exact ir h
    · exact le_trans (by omega : k ≤ k+1) (il h)
    exact le_rfl

theorem constant_before (p : Performs d g x t (u.emit k)) (pre : j < k)
    (a : Op.passive j) : sheet d x (cutOff d k t u) j = sheet d x t j := by
  funext i
  apply Plays.unchanged p a.1.2 i.isLt
  intro z _
  rw [play,Test.stagesOf]
  cases h : (u.emit k)[z / Parity.charge (RS.width d)]? with
  | none => rfl
  | some o =>
    have l := Expr.floor (List.mem_of_getElem? h)
    exact Op.still (o:=o) a (by omega) _ _ _ _

theorem Register.small (o : Register) : o.val < 112 := by
  have := o.property
  omega

theorem Register.kept (o : Register) : Op.passive o.val := by
  have := o.property
  unfold Op.passive Keeps left sum Slot.boxes denominator inverse;omega

theorem constant_bank (p : Performs d g x t (u.emit k)) (start : 112 ≤ k) :
    bank d x (cutOff d k t u) = bank d x t := by
  funext j
  exact constant_before p (j.small.trans_le start) j.kept

theorem combine {flag : Bool} (p : Op.Tick d x g t (.join k flag))
    (safe : left < k) (h : k < Slot.boxes) :
    sheet d x (t+Parity.charge (RS.width d)) k =
      (if flag then Wire.mul else Wire.plus) (sheet d x t (k+1)) (sheet d x t k) := by
  cases flag
  · exact Op.plus p h
  exact Op.times p safe h

end Gacs.Paper.Uniform.Live.Recover.Tree

