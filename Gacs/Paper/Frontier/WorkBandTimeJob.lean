module

public import Gacs.Paper.Frontier.WorkBandVisitPrep

/-! §19.5. Every live call inside the scheduled reader interval carries the corresponding complement request at its exact local offset, with the correct index and destination. -/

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


variable {d : ℕ}

def slotOpen (s : Level) (r y : Fin 3) :=
  Wave.origin s r + Eval.unit s + Systematic.pre (localVisit s 0) r.val +
    (dataSlot y).val*(localVisit s 0).code

theorem slotLast (s : Level) (r y : Fin 3) :
    copyEnd (localVisit s 0) r (dataSlot y) = slotOpen s r y + (localVisit s 0).code := by
  rw [copyEnd,slotOpen,Nat.succ_mul,Nat.add_assoc]
  simp only [localVisit,Nat.add_assoc]

theorem visitIn (s : Level) (i : ℤ) (r y : Fin 3)
    (pay : 400000000 ≤ s.plan.R)
    (left : slotOpen s r y ≤ d)
    (right : d < slotOpen s r y + (localVisit s 0).code) :
    ((⟨s,i,305⟩ : Live.Visit)).compute (Live.clock s d) =
      ((⟨s,i,305⟩ : Live.Visit)).comp true (sourceRail y) (Slot.arg y.val)
        (d-slotOpen s r y) := by
  let C := (localVisit s 0).code
  have endAt : d < resetAge s r := by
    have upper : copyEnd (localVisit s 0) r (dataSlot y) ≤ sendAge s r :=
      (Loading.room (Loading.paid (s:=s) 0 pay) r (dataSlot y)).2.2.1
    rw [slotLast,sendAge,Desk.begin] at upper
    unfold resetAge;omega
  have start : Wave.origin s r + Eval.unit s + Systematic.pre (localVisit s 0) r.val ≤ d :=
    le_trans (Nat.le_add_right _ _) left
  have sep : sincePrep s r d = (d-slotOpen s r y) + (dataSlot y).val*C := by
    unfold sincePrep slotOpen C at *;omega
  have ok : d-slotOpen s r y < C := by unfold C;omega
  have idx : sincePrep s r d / C = (dataSlot y).val := by
    rw [sep,Nat.add_mul_div_right _ _ (by omega : 0 < C),Nat.div_eq_of_lt ok,zero_add]
  rw [prepCall s i r y start endAt idx]
  change _ = ((⟨s,i,305⟩ : Live.Visit)).comp _ _ _ _
  have mod : sincePrep s r d % (localVisit s 0).code = d-slotOpen s r y := by
    have z := Nat.mod_add_div (sincePrep s r d) C
    rw [idx,Nat.mul_comm C] at z
    exact Nat.add_right_cancel (z.trans sep)
  rw [mod]

theorem scheduledReader (budget : 400000000 ≤ j.s.plan.R) (r y : Fin 3) (i : ℤ)
    (left : jobBegin j.s r y ≤ d) (right : d < jobEnd j.s r y) :
    ((⟨j.s,i,305⟩ : Live.Visit)).compute (Live.clock j.s d) =
      ((⟨j.s,i,305⟩ : Live.Visit)).comp true (sourceRail y) (Slot.arg y.val)
        (2*j.s.Q + d-jobBegin j.s r y) := by
  have fin := (jobSpan a j r y).2.2
  rw [slotLast] at fin
  have base : jobBegin j.s r y = slotOpen j.s r y + 2*j.s.Q := rfl
  rw [visitIn j.s i r y budget (by omega) (by omega)]
  rw [show d-slotOpen j.s r y = 2*j.s.Q+d-jobBegin j.s r y by omega]
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
