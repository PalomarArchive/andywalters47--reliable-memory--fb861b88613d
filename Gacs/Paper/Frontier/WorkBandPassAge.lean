module

public import Gacs.Paper.Frontier.WorkBandActualReader

/-! §19.5. Identify every physical Compute operation during each of the two Legalize passes on each of the three words, including the gap and final vote. -/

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


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

def cycleAt (s : Level) (h : Fin 6) :=
  enter s + h.val * (localVisit s 0).legalPeriod

def bank (h : Fin 6) := Systematic.firstSource (h.val/2)

theorem bank_small (h : Fin 6) : bank h < 30 :=
  (Systematic.source_limits _).2.trans_lt (by decide)

theorem dates (s : Level) (h : Fin 6) (room : 400000000 ≤ s.plan.R) :
    s.compute ≤ cycleAt s h ∧
    cycleAt s h + (localVisit s 0).legalPeriod ≤ Warp.ready (localVisit s 0) ∧
    Warp.ready (localVisit s 0) < resetAge s 0 ∧
    resetAge s 0 + 18*s.Q < s.process := by
  let v := localVisit s 0
  have high : 6*v.legalPeriod + 5*v.code + 6*s.Q ≤ Eval.unit s :=
    (v.phase (Loading.paid (s:=s) 0 room)).1
  have t := Nat.mul_le_mul_right v.legalPeriod h.isLt
  rw [Nat.succ_mul] at t
  have q := (stages s).1
  change s.compute ≤ enter s + h.val*v.legalPeriod ∧
    enter s + h.val*v.legalPeriod + v.legalPeriod ≤ s.compute + (Eval.unit s + 6*v.legalPeriod) ∧
    s.compute + (Eval.unit s + 6*v.legalPeriod) < resetAge s 0 ∧ _
  have zero : resetAge s 0 = s.compute + 2*Eval.unit s := by
    simp [resetAge,Wave.origin]
  refine ⟨?_,?_,?_,(interval s 0 room).2.2.1⟩ <;> unfold enter at * <;> omega

theorem divide (h : Fin 6) {d m : ℕ} (before : d < m) :
    (h.val*m+d)/(2*m) = h.val/2 := by
  apply Nat.div_eq_of_lt_le
  · fin_cases h <;> simp <;> omega
  · fin_cases h <;> simp <;> omega

theorem during (s : Level) (i : ℤ) (h : Fin 6) (room : 400000000 ≤ s.plan.R)
    (bound : d < (localVisit s 0).legalPeriod) :
    let v := (⟨s,i,305⟩ : Live.Visit)
    v.compute (Live.clock s (cycleAt s h+d)) = v.legalize (bank h) d := by
  intro v
  obtain ⟨_,stop,last,_⟩ := dates s h room
  have late : cycleAt s h+d < resetAge s 0 := (Nat.add_lt_add_left bound _).trans (stop.trans_lt last)
  have zero : Wave.origin s 0 = s.compute := by simp [Wave.origin]
  have paid : h.val*(localVisit s 0).legalPeriod+d < 6*(localVisit s 0).legalPeriod := by
    have p := Nat.mul_le_mul_right (localVisit s 0).legalPeriod h.isLt
    rw [Nat.succ_mul] at p
    omega
  have diff : cycleAt s h+d-Wave.origin s 0-Eval.unit s =
      h.val*(localVisit s 0).legalPeriod+d := by unfold cycleAt enter;omega
  dsimp only [v]
  rw [visitPrep s i 0 (by unfold cycleAt enter;omega) late,diff,Visit.prepare]
  have per : (⟨s,i,305⟩ : Live.Visit).legalPeriod = (localVisit s 0).legalPeriod := rfl
  rw [per]
  simp only [Fin.val_zero,beq_self_eq_true,decide_eq_true paid,Bool.true_and,ite_true,
    divide h bound]
  rw [Nat.add_comm (_*_ ) d,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt bound]
  rfl

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
