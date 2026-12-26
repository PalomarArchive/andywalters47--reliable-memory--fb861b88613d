module

public import Gacs.Paper.Uniform.LiveRecoverPrice
public import Gacs.Paper.Uniform.LiveParityFunds

/-! §11.6 → §19.5. A literal upper-bound check need not be free. At one million complete serial square passes on the control, utility and Rand prefix, the separate verifier still costs at most Q logical pulses on every installed level. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Eleven Parity Parity.Height Access Desk

def panel (s : Level) (f : ℕ) := Desk.stem f s + 1
variable {r : ℕ} (s : Level) (f : ℕ) (ok : Scale s.plan r)
    (fund : funded s.plan) (large : scalarPrice f s.plan.h ≤ s.plan.a)

include ok fund large

theorem checkFunds : 1000000 * (panel s f)^2 ≤ s.Q := by
  let m := Fabric.multiplier (Store.coefficient f s.plan.h) s.plan.h
  have w : m*64000 ≤ s.plan.a := large
  have z := floorSize s ok
  have p : 0 < s.plan.a := by omega
  have r0 : 1000000 * m^2 * 64000 ≤ s.plan.R := by
    rw [ok.rate]
    have t : m ≤ s.plan.a := by omega
    calc
      _ ≤ 1000000 * s.plan.a^2 * 64000 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _))
      _ = (1000000 * 64000) * s.plan.a^2 := by ring
      _ ≤ 210*s.plan.a^3 * s.plan.a^2 :=
        Nat.mul_le_mul_right _ ((by decide : 1000000*64000 ≤ 210*729^3).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z _)))
      _ = 210 * s.plan.a^5 := by ring
  have q := Fabric.all_levels s fund _ r0
  have fits : panel s f ≤ Frontier.Upper.total s (Desk.slots f s) := by
    change Desk.stem f s + 1 ≤ Desk.stem f s + (3+_)
    omega
  have cap : panel s f ≤ m*(Fabric.basis s+1) :=
    fits.trans (Fabric.linear s (Desk.slots f s) _ (Store.affordable s f))
  apply (Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left cap 2)).trans
  rw [Nat.mul_pow,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))).trans q

theorem completeSlot (v : Visit) (place : v.s = s)
    (installed : s.plan.h = 129) (setup : v.setup = 305)
    {ops duration : ℕ} (h : ops ≤ localLimit) (durationBound : duration ≤ 1000000 * (panel s f)^2) :
    2*s.Q + 3*(ticks s ops + duration) + 2*s.Q ≤ v.code := by
  have m := packed s ok installed
  have a := plenty s ok
  have k := Nat.mul_le_mul_right (Parity.charge (54*s.P)) h
  have q := (stages s).1
  have l := durationBound.trans (checkFunds s f ok fund large)
  unfold localLimit at k
  rw [ticks,sums,sweepTime,Parity.scans,Parity.span,Visit.code,setup,place]
  omega

end
end Gacs.Paper.Uniform.Live.Recover

