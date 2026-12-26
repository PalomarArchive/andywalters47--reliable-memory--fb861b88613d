module

public import Gacs.Paper.Frontier.WorkBandPrivatePins

/-! §19.5. Before Legalize the source banks cannot change. From the end of Legalize through every send phase the two source rails at all occupied taps are quiet, despite arbitrary other selected work. -/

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

theorem otherPrep (site : i < j.s.Q) (low : k < 8)
    (done : Warp.ready (localVisit j.s 0) ≤ d) :
    let r := (Live.clock j.s d).round
    let q := (Live.clock j.s d).tick - (Live.clock j.s d).unit
    silentAt Receiver.program ((localVisit j.s i).prepare r q) k := by
  intro r q
  have late : ¬ (r = 0 ∧ q < 6*(localVisit j.s i).legalPeriod) := by
    rintro ⟨z,now⟩
    change (d-j.s.compute)/(j.s.compute/3) = 0 at z
    have eq := Nat.mod_add_div (d-j.s.compute) (j.s.compute/3)
    rw [z,Nat.mul_zero,Nat.add_zero] at eq
    change (d-j.s.compute)%(j.s.compute/3) - Eval.unit j.s < 6*(localVisit j.s 0).legalPeriod at now
    change j.s.compute + (Eval.unit j.s + 6*(localVisit j.s 0).legalPeriod) ≤ d at done
    omega
  simp only [Visit.prepare,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,ite_eq_right late]
  generalize q - (if r=0 then 6*(localVisit j.s i).legalPeriod else 0) = n
  generalize n / (localVisit j.s i).code = idx
  split
  · apply otherReader a j site low <;> decide
  split
  · exact noJob
  split
  · apply otherReader a j site low
    · cases (decide (3 ≤ idx)) <;> decide
    · unfold Slot.arg;omega
    · unfold Slot.arg;split <;> decide
  exact otherSide _ _ _ low

theorem stableAfter (site : i < j.s.Q) (low : k < 8)
    (done : Warp.ready (localVisit j.s 0) ≤ d) :
    silentAt Receiver.program ((localVisit j.s i).compute (Live.clock j.s d)) k := by
  rw [Visit.compute]
  split
  · exact noJob
  next h =>
    have bound : (Live.clock j.s d).round < 3 := by
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h;omega
    split
    · split
      · exact flagsSilent i _ (by omega)
      exact noJob
    split
    · exact otherPrep a j site low done
    split
    · exact otherOutput a j site low (Or.inl rfl) (Or.inl (by unfold Slot.vote;omega))
    split
    · exact otherOutput a j site low (Or.inr rfl) (Or.inr rfl)
    exact noJob

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
