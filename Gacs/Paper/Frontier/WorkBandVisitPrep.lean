module

public import Gacs.Paper.Frontier.WorkBandKeepPin

/-! §19.5. Identify the request at every pitch throughout each scheduled call. Arithmetic uses the actual three-round clock and the extra Legalize prefix of the first round. -/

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
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


open Systematic

variable {d : ℕ}

def sincePrep (s : Level) (r : Fin 3) (d : ℕ) :=
  d - Wave.origin s r - Eval.unit s - Systematic.pre (localVisit s 0) r.val

theorem visitPrep (s : Level) (i : ℤ) (r : Fin 3)
    (lo : Wave.origin s r + Eval.unit s ≤ d) (hi : d < resetAge s r) :
    ((⟨s,i,305⟩ : Live.Visit)).compute (Live.clock s d) =
      ((⟨s,i,305⟩ : Live.Visit)).prepare r.val (d-Wave.origin s r-Eval.unit s) := by
  have start : Wave.origin s r ≤ d := by omega
  have endAt : d < Wave.origin s r + Eval.span s := by
    unfold resetAge Eval.unit at hi;omega
  have val := Wave.active s i r (t:=Wave.date s i d)
    (by rw [Wave.date_count]; exact start)
    (by rw [Wave.date_count]; exact endAt)
  rw [Wave.offset,Wave.date_count] at val
  obtain ⟨lu,hu,rem,div⟩ := val
  change (d-s.compute)%(s.compute/3) = d-Wave.origin s r at rem
  change (d-s.compute)/(s.compute/3) = r.val at div
  have low : ¬ d-Wave.origin s r < s.compute/3/4 := by unfold Eval.unit Eval.span at lo; omega
  have high : d-Wave.origin s r < 2*(s.compute/3/4) := by
    unfold resetAge Eval.unit Eval.span at hi; omega
  simp only [Visit.compute,Live.clock,show s.compute ≤ d ∧ d < s.process from ⟨lu,hu⟩,
    div,rem,decide_eq_false (not_le.mpr r.isLt),
    ite_eq_right low,ite_eq_left high]
  rfl

theorem prepCall (s : Level) (i : ℤ) (r y : Fin 3)
    (base : Wave.origin s r + Eval.unit s + Systematic.pre (localVisit s 0) r.val ≤ d)
    (hi : d < resetAge s r) (index : sincePrep s r d / (localVisit s 0).code =
      (dataSlot y).val) :
    ((⟨s,i,305⟩ : Live.Visit)).compute (Live.clock s d) =
    ((⟨s,i,305⟩ : Live.Visit)).comp true (sourceRail y) (Slot.arg y.val)
      (sincePrep s r d % (localVisit s 0).code) := by
  rw [visitPrep s i r (by omega) hi]
  let v := (⟨s,i,305⟩ : Live.Visit)
  have late : ¬ (r.val = 0 ∧ d-Wave.origin s r-Eval.unit s < 6*v.legalPeriod) := by
    rintro ⟨eq,h⟩
    rw [Systematic.pre,ite_eq_left eq] at base
    change d-Wave.origin s r-Eval.unit s < 6*(localVisit s 0).legalPeriod at h
    omega
  change ¬ (r.val = 0 ∧ d-Wave.origin s r-Eval.unit s < 6*((⟨s,i,305⟩ : Live.Visit)).legalPeriod) at late
  simp only [Visit.prepare,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  rw [ite_eq_right late]
  have c : ((⟨s,i,305⟩ : Live.Visit)).code = (localVisit s 0).code := rfl
  have l : ((⟨s,i,305⟩ : Live.Visit)).legalPeriod = (localVisit s 0).legalPeriod := rfl
  rw [l,c]
  unfold sincePrep Systematic.pre at index
  rw [index]
  fin_cases y <;> rfl
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
