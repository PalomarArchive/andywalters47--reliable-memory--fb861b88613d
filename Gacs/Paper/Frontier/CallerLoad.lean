module

public import Gacs.Paper.Frontier.CallerKept

/-! §19.1. Loading the parity work area copies old narrow result bits through the Rand coordinate. Unused information coordinates receive zero, whatever was left on their work tracks. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
namespace Field
variable {start finish : ℕ} {q v d r : Time}
variable (ray : Survey a j o u b m)
open Live.Caller.PulseIO (opening ops)
open Live.Parity.Pulse
variable {f : ℕ → Orders} {k : ℕ}
open Live.Caller.PulseIO (phase)
open Live.Caller.Last (row hasSlot)
variable {z₀ : ℕ}
variable (awake : ¬wipe a j o u b)
variable (on : i < j.s.Q)
include ray on awake

theorem store (lo : opening j.s l ≤ clockAt a j o i q)
    (hi : clockAt a j o i q < Live.Caller.PulseIO.offset j.s l)
    (before : u < q) (end' : v ≤ b) (call : PhysicalRead j.A (Nineteen.place j.s o i) q v) :
    plane a j o v i (Live.low resultSlot) = plane a j o q i (Live.low resultSlot) ∧
    plane a j o v i Header.prepared =
      if i ≤ Desk.stem Access.fixed j.s then plane a j o q i (Live.low resultSlot) else false := by
  have e := Live.Caller.PulseIO.warm l i hi
  have stop : clockAt a j o i q < opening j.s l + fee j.s := by
    have w := (Live.Caller.PulseIO.schedule (s:=j.s) a.scale l 0 (Nat.zero_le _)).2
    rw [Live.Caller.PulseIO.moment,Nat.mul_zero,Nat.add_zero] at w
    exact hi.trans_le w
  have p : own (Live.low resultSlot) := by unfold own;decide
  have read : insidePort j.s i (none,Live.low resultSlot) :=
    ⟨p,by intro z; contradiction,on⟩
  have free : Live.low resultSlot ≠ Header.prepared := by decide
  constructor
  · have h := pulse a j ray on awake before end' call lo stop p
      (by rw [e];rfl) (by rw [e,Parity.other _ free];trivial)
    rw [e,Parity.other _ free,actBit] at h;exact h
  have ok : inputs (insidePort j.s i) (Live.Caller.PulseIO.load j.s i) := by
    unfold Live.Caller.PulseIO.load
    split
    · exact read
    trivial
  have h := pulse a j ray on awake before end' call lo stop
    (by unfold own;decide : own Header.prepared) (by rw [e];rfl) (by rw [e,Parity.written];exact ok)
  rw [h,e,Parity.written,Live.Caller.PulseIO.load]
  split <;> rfl

end Field

end
end Gacs.Paper.Frontier.Caller

