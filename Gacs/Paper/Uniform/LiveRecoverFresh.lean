module

public import Gacs.Paper.Uniform.LiveRecoverInput
public import Gacs.Paper.Uniform.LiveParityDedicated

/-! §§13.3,19.1. Each local field instruction works from occupied old operands. No source is a destination of its own repeated physical call, including at the intermediate product and reciprocal pulses. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

open Parity.Pulse
variable {w z : ℕ}

theorem Register.owned (a : Register) : own a.val := by
  have := a.property
  unfold own;omega

def Stack (k : ℕ) := 112 ≤ k ∧ k < Slot.boxes

def inScope : Op → Prop
  | .load k _ | .inv k => Stack k
  | .join k _ => Stack k ∧ Stack (k+1)

theorem stackOwn (h : Stack k) : own k := by
  unfold Stack Slot.boxes at h;unfold own;omega

theorem stackFit {u : Expr} {o : Op} (l : 112 ≤ k) (h : k+u.height ≤ Slot.boxes)
    (a : o ∈ u.emit k) : inScope o := by
  induction u generalizing k with
  | load z =>
    rw [Expr.emit,List.mem_singleton] at a
    subst o;exact ⟨l,h⟩
  | inv u ih =>
    rw [Expr.emit,List.mem_append,List.mem_singleton] at a
    rcases a with m|rfl
    · exact ih l h m
    rw [Expr.height] at h
    exact ⟨l,by have := u.positive;omega⟩
  | join f s r is ir =>
    rw [Expr.emit,List.mem_append,List.mem_append,List.mem_singleton] at a
    rw [Expr.height] at h
    rcases a with (m|m)|rfl
    · exact ir l (by omega) m
    · exact is (by omega) (by omega) m
    have := s.positive
    exact ⟨⟨l,by omega⟩,⟨by omega,by omega⟩⟩

theorem invokeFresh (u : Inputs) (pos : 0 < w) (dest : own u.dest) (diff : acc ≠ u.dest)
    (a : ∀ i, inputs (fresh left) (u.a i)) (b : ∀ i, inputs (fresh right) (u.b i)) :
    Pulse.safe w (invoke w u z) := by
  unfold invoke
  by_cases v : z = 0
  · simp only [ite_eq_left v]
    exact fun i h => solo h rfl (by unfold own left;omega) (a i)
  by_cases t : z = 1
  · simp only [ite_eq_right v,ite_eq_left t]
    exact fun i h => solo h rfl (by unfold own right;omega) (b i)
  by_cases x : z < productCost w + 2
  · simp only [ite_eq_right v,ite_eq_right t,ite_eq_left x]
    exact field pos (by omega)
  simp only [ite_eq_right v,ite_eq_right t,ite_eq_right x]
  exact fun _ h => Pulse.copy h rfl dest (by unfold own acc;omega) diff

theorem reciprocalFresh (pos : 0 < w) (z : ℕ) : Pulse.safe w (jobs w reciprocalOps z) := by
  unfold jobs
  apply invokeFresh _ pos
  · rw [rec_dest];unfold own inverse;omega
  · rw [rec_dest];decide
  all_goals intro i;unfold reciprocalOps;split_ifs <;>
    simp [inputs,fresh,fromSlot,constant,own,left,right,inverse,denominator]

end Gacs.Paper.Uniform.Live.Recover.Tree

