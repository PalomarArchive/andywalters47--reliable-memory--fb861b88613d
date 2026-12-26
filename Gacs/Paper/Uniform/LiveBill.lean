module

public import Gacs.Paper.Uniform.LiveProc

/-! I → F. Charge the new wide work against actual (12.3).
C is the bound on a codec setup and local overhead before adding
the 42Q reservation for the 2Q pass and two protected copies.
The hypotheses concern sizes and numerical reservations. Physical
handoffs, clean columns and the actual coding pass are separate. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Twenty

def codecFee (C : ℕ) := C+42
def cycleFee (C : ℕ) := 201 + 3*(121+8*codecFee C)
def parserFee (C : ℕ) := 282 + 9*codecFee C
def procFee (C : ℕ) := 100 + cycleFee C + 3*parserFee C + 421
def quarterFee (C : ℕ) := 6*(3*(120+2*codecFee C)+1) + 5*codecFee C + 6
def calendarFee (C : ℕ) := max (12*quarterFee C) (procFee C)

variable (s : Level)

theorem thick : span s ≤ s.Q := by
  have h : s.plan.a*s.P = s.next.P := (Eleven.pack_eq s.plan s.n).2.symm
  have p : 0 < s.plan.a := (Eleven.lengths s.plan s.n).1
  have u : s.next.P * columns s = s.Q := (Eleven.integral_track s.plan s.n).1
  exact (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left s.P p).trans_eq h)).trans_eq u

theorem many : 1 ≤ s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1

theorem few : mailCount s ≤ s.next.P :=
  (Nat.sub_le _ _).trans (s.plan.narrow.trans (Eleven.divides_colony s.plan (s.n+1)).1)

namespace Visit
variable (v : Visit)

theorem cycleBound : v.cycle true ≤ cycleFee v.setup * v.s.Q := by
  simp only [cycle,runSlice,↓reduceIte,cycleFee,codecFee,code,gap]
  linarith only [thick v.s]

theorem passBound : v.passCost ≤ parserFee v.setup * v.s.next.P * v.s.Q := by
  have q := Nat.mul_le_mul_right v.s.Q (many v.s)
  have d := Nat.mul_le_mul_right (81*v.s.Q) (few v.s)
  have c := Nat.mul_le_mul_left (81 + 120 + 9*(v.setup+42)) q
  unfold passCost parserFee drawers perDrawer gap code codecFee
  linarith only [c,d]

theorem overall : v.total ≤ procFee v.setup * v.s.next.P * v.s.Q := by
  have q := Nat.mul_le_mul_right v.s.Q (many v.s)
  have k := Nat.mul_le_mul_left v.s.next.P v.cycleBound
  unfold total refreshCost procFee gap
  linarith only [q,k,v.passBound]

/-- The programmed copy and command windows fit strictly
before Grow, including all idle guards, for this one
level-independent minimum R. -/
theorem inTime (h : calendarFee v.setup ≤ v.s.plan.R) :
    v.s.process + v.total ≤ v.s.growing := by
  have m := (max_le_iff.mp h).2
  exact Nat.add_le_add_left (v.overall.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ m))) _

theorem quarterBound (h : calendarFee v.setup ≤ v.s.plan.R) :
    quarterFee v.setup * v.s.Q ≤ v.s.compute / 3 / 4 := by
  have r := (max_le_iff.mp h).1
  have a := v.s.plan.positive
  have b := many v.s
  have t := Nat.mul_le_mul_right v.s.Q
    (r.trans ((Nat.le_mul_of_pos_left v.s.plan.R a).trans
      (Nat.le_mul_of_pos_right _ b)))
  unfold Level.compute
  rw [Nat.mul_assoc 12] at t
  omega

theorem phase (h : calendarFee v.setup ≤ v.s.plan.R) :
    6*v.legalPeriod + 5*v.code + 6*v.s.Q ≤ v.s.compute / 3 / 4 ∧
    2 + 2*v.code + 2*v.s.Q ≤ v.s.compute / 3 / 4 := by
  have b := v.quarterBound h
  unfold quarterFee codecFee at b
  unfold legalPeriod gap code
  constructor
  · linarith only [b]
  linarith only [b,(stages v.s).1,Nat.zero_le (v.setup*v.s.Q)]

end Visit
end Gacs.Paper.Uniform.Live
