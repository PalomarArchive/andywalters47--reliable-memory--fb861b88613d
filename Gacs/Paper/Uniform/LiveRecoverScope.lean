module

public import Gacs.Paper.Uniform.LiveRecoverExec
public import Gacs.Paper.Uniform.LiveRecoverSmall

/-! §19.5. Exact number and stack depth of the validation instructions for the installed control fields at every height. Include the two separate tests for vacant kind and the negative draw. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

open Frontier
variable (q : Level)
set_option maxRecDepth 2400
def noDraw (H : ℕ) : Gate := .upper (H-1) 1 1
def quiz (q : Level) (H : ℕ) :=
  ((valid q).emit 112 ++ vacant.emit 113) ++ (noDraw H).emit 114

theorem size : (valid q).length = 189 := by rfl
set_option maxHeartbeats 980000 in
theorem depth : (valid q).highest = 6 := by rfl

theorem length : (quiz q H).length = 191 := by
  simp only [quiz,List.length_append,Gate.length_emit,size]
  rfl

def stage (q : Level) (H : ℕ) : Job := Album.play (duration H) (issue H) (quiz q H)
def price (H : ℕ) := 191*duration H

theorem window (w : Plays H x t (price H) (stage q H)) : reads H x t (quiz q H) := by
  unfold reads Album.Reads
  rw [length]
  exact w

theorem noDrawReads (H : ℕ) (w : Line) :
    Gate.apply w (noDraw H) = !(w (H-1)) := by
  rw [noDraw,Gate.apply,amount,Nat.ofBits_succ]
  have empty (f : Fin 0 → Bool) : Nat.ofBits f = 0 := by
    have l := Nat.ofBits_lt_two_pow f
    omega
  rw [empty]
  change decide (2 * 0 + (w (H-1)).toNat < 1) = _
  cases w (H-1) <;> rfl

theorem cost (h : 0 < H) : price H + 50 ≤ 1000000*H^2 := by
  have hh := Nat.le_self_pow (by decide : 2 ≠ 0) H
  unfold price duration checkTime Parity.scans Parity.span
  nlinarith

end Gacs.Paper.Uniform.Live.Recover.Test

