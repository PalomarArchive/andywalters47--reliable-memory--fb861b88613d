module

public import Gacs.Paper.Uniform.LiveRecoverSolver

/-! §19.1. Allocate the received symbols directly from the real low data and high check slots. The only initial state read by the solver is these two bands. The last committed field word is taken from the systematic prefix of the decoded array. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

variable {x : Trace} {l w : ℕ}
def band (w n l i : ℕ) := if i < n*w then Live.low l else Live.high l

def loadWord (w n l : ℕ) : Job :=
  fun _ i => write received.val (.copy (none,band w n l i))

def observed (d n l : ℕ) (v : Plane) : Fin (n+2*4) → Wire.Row d :=
  fun i k => v (RS.width d*i.val+k.val)
    (if i.val < n then Live.low l else Live.high l)

theorem bandAddress (h : i < w) (g : ℕ) :
    band w n l (w*g+i) = if g < n then Live.low l else Live.high l := by
  rw [band,Nat.mul_comm w g]
  by_cases v : g < n
  · have u := Nat.mul_le_mul_right w v
    rw [Nat.succ_mul] at u
    rw [ite_eq_left (by omega),ite_eq_left v]
  have u := Nat.mul_le_mul_right w (Nat.le_of_not_gt v)
  rw [ite_eq_right (by omega),ite_eq_right v]

theorem loaded (p : Plays (widthOf d (n+2*4)) x t (Parity.charge (RS.width d))
    (loadWord (RS.width d) n l)) (lowOK : Live.low l < 80) (highOK : Live.high l < 80) :
    slot d (n+2*4) x (t+Parity.charge (RS.width d)) received = observed d n l (x t) := by
  funext g j
  obtain ⟨z,b⟩ := Nat.exists_eq_succ_of_ne_zero (charged (RS.width d)).ne'
  let y := RS.width d*g.val+j.val
  have inside : y < widthOf d (n+2*4) := by have := bounds g d;unfold y;omega
  have e : band (RS.width d) n l y < 80 := by unfold band;split <;> assumption
  have q : x (t+z) y (band (RS.width d) n l y) = x t y (band (RS.width d) n l y) := by
    apply Plays.unchanged (f:=loadWord (RS.width d) n l) (fun u v => p u (by omega))
      (by unfold Slot.boxes;omega) inside
    intro _ _
    exact other _ (by change _ ≠ 97;omega)
  have pulse := p z (by omega) _ inside _ received.kept.1.2
  rw [loadWord,written] at pulse
  rw [b]
  exact pulse.trans (q.trans (by unfold y;rw [bandAddress j.isLt];rfl))

open Tape
def rawJob (w n l : ℕ) :=
  thenJob (Parity.charge w) (loadWord w n l) (Tape.emit (n+2*4) w solver)

def decodeTime (n w : ℕ) := Parity.charge w + fee (n+2*4) w solver

theorem lowWord (p : Plays (widthOf d (n+2*4)) x t (decodeTime n (RS.width d))
    (rawJob (RS.width d) n l)) (lowOK : Live.low l < 80) (highOK : Live.high l < 80)
    (i : Fin n) (j : Fin (RS.width d)) :
    x (t+decodeTime n (RS.width d)) (RS.width d*i.val+j.val) proposed.val =
      Wire.decode (n:=n) (t:=4) (observed d n l (x t)) i j := by
  obtain ⟨start,rest⟩ := split_run p
  rw [← loaded start lowOK highOK,← decoded rest i,decodeTime,← Nat.add_assoc]
  rfl

end Gacs.Paper.Uniform.Live.Recover.Tree

