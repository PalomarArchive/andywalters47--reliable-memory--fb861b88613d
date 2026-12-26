module

public import Gacs.Paper.Frontier.WorkBandJobFee

/-! §§11.6, 19.5. The three decoder slots are funded for the installed interpreter at every height, including both quiet margins. Their strict end precedes the argument read and its subsequent reset. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Caller.Field Loading Loading.Recheck
open Live.Parity.Height Live.Recover
variable {g : Goal} {K : ℕ} {cfg : Plan} {reader : Literal cfg 128}
    (a : Assembly.Sized g K reader)
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


open Live.Recover.Tree

theorem readerFits :
    2*j.s.Q + 3*jobCost j.s + 2*j.s.Q ≤ (localVisit j.s 0).code := by
  have m := Recover.packed j.s a.scale a.width
  have p := Recover.plenty j.s a.scale
  have k := Nat.mul_le_mul_right (Parity.charge (54*j.s.P)) (show
      1 + Tape.solver.instructions ≤ localLimit from by
        have := Tape.chargedWork
        unfold localLimit
        omega)
  have q := (stages j.s).1
  have l := (Test.affording (show 0 < wordLength j.s from Nat.zero_lt_succ _)).trans
    (validatorFits a j)
  unfold localLimit at k
  rw [jobCost,Ribbon.duration,Ribbon.metered,Recover.ticks,Recover.sums,Recover.sweepTime,
    Parity.scans,Parity.span,Visit.code]
  simp only [localVisit]
  omega

def jobBegin (s : Level) (r y : Fin 3) :=
  let v := localVisit s 0
  Wave.origin s r + Eval.unit s + Systematic.pre v r.val + (dataSlot y).val*v.code + 2*s.Q
def jobEnd (s : Level) (r y : Fin 3) := jobBegin s r y + 3*jobCost s

theorem jobSpan (r y : Fin 3) :
    j.s.compute ≤ jobBegin j.s r y ∧
    jobBegin j.s r y ≤ jobEnd j.s r y ∧
    jobEnd j.s r y + 2*j.s.Q ≤ copyEnd (localVisit j.s 0) r (dataSlot y) := by
  have lower : j.s.compute ≤ Wave.origin j.s r := Nat.le_add_right _ _
  have upper := readerFits a j
  unfold jobEnd jobBegin copyEnd
  simp only [Nat.succ_mul,localVisit] at *
  omega

theorem jobDates (budget : 400000000 ≤ j.s.plan.R) (r y : Fin 3) :
    j.s.compute ≤ jobEnd j.s r y ∧ jobEnd j.s r y ≤ sendAge j.s r ∧
      resetAge j.s r ≤ j.s.process := by
  obtain ⟨l,u,h⟩ := jobSpan a j r y
  have early : copyEnd (localVisit j.s 0) r (dataSlot y) ≤ sendAge j.s r :=
    (Loading.room (Loading.paid (s:=j.s) 0 budget) r (dataSlot y)).2.2.1
  have late := (interval j.s r budget).2.2.1
  exact ⟨l.trans u,by omega,by omega⟩
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
