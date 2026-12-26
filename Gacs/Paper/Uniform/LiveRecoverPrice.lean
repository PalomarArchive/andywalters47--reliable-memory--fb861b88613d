module

public import Gacs.Paper.Uniform.LiveRecoverFunds

/-! §19.5. An age budget for a complete eight-moment measurement and all five locator trials, including the degenerate size-zero trial. Each of the 48 sums has one reduction sweep followed by two transport scans. The ceiling on local work is separate from realization of the gates. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Parity Parity.Height

def localLimit := 1000000
def sums := 8 + 5*8
def sweepTime (s : Level) := Parity.span (carrierWidth s) + Parity.scans (carrierWidth s)
def ticks (s : Level) (ops : ℕ) := sums * sweepTime s + ops * Parity.charge (54*s.P)
def paid (s : Level) (ops : ℕ) := 2*s.Q + 3*ticks s ops + 2*s.Q

variable {r : ℕ} (v : Visit) (ok : Scale v.s.plan r)
   (installed : v.s.plan.h = 129) (setup : v.setup = 305)

include ok installed setup

theorem slot {ops : ℕ} (h : ops ≤ localLimit) : paid v.s ops ≤ v.code := by
  have m := packed v.s ok installed
  have p := plenty v.s ok
  have k := Nat.mul_le_mul_right (Parity.charge (54*v.s.P)) h
  have q := (stages v.s).1
  unfold localLimit at k
  rw [paid,ticks,sums,sweepTime,Parity.scans,Parity.span,Visit.code,setup]
  omega

theorem legalize {ops : ℕ} (h : ops ≤ localLimit) (bill : calendarFee v.setup ≤ v.s.plan.R) :
    6*(3*(v.gap+paid v.s ops+v.code)+v.s.Q) + 5*v.code + 6*v.s.Q ≤
      v.s.compute / 3 / 4 := by
  have a := slot v ok installed setup h
  have b := (v.phase bill).1
  unfold Visit.legalPeriod at b
  omega

theorem call {ops : ℕ} (h : ops ≤ localLimit) (index : Fin 5) :
    index.val*v.code + paid v.s ops ≤ 5*v.code := by
  have a := slot v ok installed setup h
  have b := Nat.mul_le_mul_right v.code (Nat.succ_le_of_lt index.isLt)
  rw [Nat.succ_mul] at b
  omega

end
end Gacs.Paper.Uniform.Live.Recover

