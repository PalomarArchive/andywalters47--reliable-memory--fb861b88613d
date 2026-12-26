module

public import Gacs.Paper.Frontier.BankSignal
public import Gacs.Paper.Frontier.BankSpare

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

variable {s : Level}

theorem calendar (c : Option (Fin 3)) (bit : Bool) (on : i < s.Q)
    (ok : Height.Scale s.plan n)
    (lo : start s c + Pulse.fee s ≤ d) :
    plainAt ((visit s i).compute (Live.clock s d)) (Slot.box (slot c) bit) := by
  have f := watching c bit
  let w := Live.clock s d
  have origin : d = s.compute + w.round * Eval.span s + w.tick := by
    have l : s.compute ≤ d := by
      cases c <;> simp only [start,openAt,Wave.origin] at lo <;> omega
    have eq : w.tick + Eval.span s * w.round = d-s.compute := Nat.mod_add_div _ _
    rw [Nat.mul_comm] at eq
    omega
  have main : s.compute + 3*Eval.unit s + 2 ≤ d := by
    cases c <;> simp only [start,openAt,Wave.origin] at lo <;> omega
  have unit : w.unit = Eval.unit s := rfl
  have price : (visit s i).code = Pulse.fee s := rfl
  change plainAt ((visit s i).compute w) _
  rw [Visit.compute]
  split
  · exact vacant
  next go =>
    have r : w.round < 3 := Nat.lt_of_not_ge (fun bad => go (by simp [bad]))
    split
    next soon =>
      split
      next z =>
        exfalso
        rw [z,zero_mul] at origin;omega
      · exact vacant
    split
    next early =>
      refine prepareSafe _ _ _ f ?_
      intro z
      rw [z,zero_mul] at origin;omega
    split
    next target =>
      let round : Fin 3 := ⟨w.round,r⟩
      have diff : c ≠ some round := by
        rintro rfl
        change s.compute + w.round * Eval.span s + 3*Eval.unit s + 2 + _ ≤ d at lo
        omega
      exact ⟨_,rfl,skip i _ c (some round) bit ok on diff⟩
    split
    next rand =>
      rw [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at rand
      have r₂ := rand.1
      have dated := rand.2
      have diff : c ≠ none := by
        rintro rfl
        change s.compute + 2 * Eval.span s + 3*Eval.unit s + 2 + _ + _ ≤ d at lo
        rw [r₂] at origin
        omega
      exact ⟨_,rfl,skip i _ c none bit ok on diff⟩
    exact vacant

theorem blankLast (s : Level) (room : 400000000 ≤ s.plan.R) (i : ℤ)
    (end' : d+1 = s.process) : (⟨s,i,305⟩ : Live.Visit).compute (Live.clock s d) = Live.blank := by
  let w := Live.clock s d
  have unit : w.unit = Eval.unit s := rfl
  have cost := size s room
  have h : s.process = s.compute + s.compute := rfl
  have split := WorkBand.compute s room
  have pos := (stages s).1
  have a : w.tick + Eval.span s * w.round = d-s.compute := Nat.mod_add_div _ _
  have b : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit;omega
  have fb : (⟨s,i,305⟩ : Live.Visit).code = Pulse.fee s := rfl
  change (⟨s,i,305⟩ : Live.Visit).compute w = Live.blank
  rw [Visit.compute]
  split
  · rfl
  next e =>
    have nr : w.round < 3 := Nat.lt_of_not_ge (fun bad => e (by simp [bad]))
    have p : Eval.span s * w.round ≤ Eval.span s * 2 :=
      Nat.mul_le_mul_left _ (by omega)
    have len : 3*Eval.span s ≤ s.compute := by unfold Eval.span;omega
    have last : 3*w.unit+2+2*(⟨s,i,305⟩ : Live.Visit).code ≤ w.tick := by omega
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [ite_eq_right (by rw [Bool.and_eq_true,decide_eq_true_eq];omega)]

end
end Gacs.Paper.Frontier.WorkBand.Banks
