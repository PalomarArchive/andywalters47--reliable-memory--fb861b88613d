module

public import Gacs.Paper.Uniform.LiveRecoverCode

/-! §19.1. Evaluating a fixed expression on a field-word segment terminates in the stated stack register. In particular, no subroutine gets the mathematical inverse as an input. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

variable {g : ℕ} {x : Trace} {u : Expr}
open Test.Album

theorem computed (p : Performs d g x t (u.emit k)) (start : 112 ≤ k)
    (room : k+u.height ≤ Slot.boxes) :
    sheet d x (cutOff d k t u) k = u.eval g (bank d x t) := by
  induction u generalizing k t with
  | load a =>
    rw [cutOff,Expr.emit,List.length_singleton,one_mul]
    rw [Expr.height] at room
    exact Op.loading (Test.Album.single p) room
  | inv u ih =>
    rw [Expr.emit] at p
    obtain ⟨first,last⟩ := Test.Album.split p (charged _)
    rw [Expr.height] at room
    have left := ih first start room
    have value := Op.reciprocate (Test.Album.single last) (by have := u.positive;omega)
    unfold cutOff at *
    rw [Expr.emit,List.length_append,List.length_singleton,add_mul,one_mul,← Nat.add_assoc,
      value,left]
    rfl
  | join flag l r il ir =>
    rw [Expr.emit] at p
    obtain ⟨pair,last⟩ := Test.Album.split p (charged _)
    obtain ⟨rightPart,leftPart⟩ := Test.Album.split pair (charged _)
    rw [List.length_append,add_mul,← Nat.add_assoc] at last
    rw [Expr.height] at room
    have a := ir rightPart start (by omega)
    have b := il leftPart (by omega) (by omega)
    have q : k < Slot.boxes := by omega
    have h := constant_before leftPart (j:=k) (by omega) (by
      unfold Op.passive Keeps sum denominator inverse;omega)
    have same := constant_bank rightPart start
    have value := combine (Test.Album.single last) (by unfold left;omega) q
    unfold cutOff at *
    rw [Expr.emit,List.length_append,List.length_singleton,add_mul,one_mul,← Nat.add_assoc,
      List.length_append,add_mul,← Nat.add_assoc,value,b,same,h,a]
    cases flag <;> rfl

end Gacs.Paper.Uniform.Live.Recover.Tree

