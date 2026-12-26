module

public import Gacs.Paper.Frontier.BankStripe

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

def openAt (s : Level) (r : Fin 3) := Wave.origin s r + 3*Eval.unit s+2
def start (s : Level) : Option (Fin 3) → ℕ
  | some r => openAt s r
  | none => openAt s 2 + Pulse.fee s

def slot : Option (Fin 3) → ℕ
  | some r => Slot.vote r.val
  | none => drawSlot

def command (s : Level) (i t : ℕ) : Option (Fin 3) → Need
  | some r => ⟨s,i,t,.result,false,.cpt,whole (Slot.vote r.val)⟩
  | none => ⟨s,i,t,.random,false,.rand,whole drawSlot⟩

def prep (s : Level) (c : Option (Fin 3)) (w i : ℕ) :=
  Syntax.prepareNarrow (command s i (w-start s c) c)

theorem size (s : Level) (room : 400000000 ≤ s.plan.R) :
    2 + 2*Pulse.fee s + 2*s.Q ≤ Eval.unit s := by
  have := WorkBand.compute s room
  have := (stages s).1
  simp only [Eval.unit,Eval.span,Pulse.fee,Visit.code]
  omega

theorem paid (s : Level) (room : 400000000 ≤ s.plan.R) (c : Option (Fin 3)) :
    s.compute ≤ start s c ∧ start s c + Pulse.fee s + 2*s.Q ≤ s.process := by
  have h := size s room
  have unit : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit;omega
  have ul (r : Fin 3) : s.compute ≤ Wave.origin s r := Nat.le_add_right _ _
  cases c with
  | some r =>
    have := ul r
    have := (Wave.room s r).1
    simp only [start,openAt];omega
  | none =>
    have := ul 2
    have := (Wave.room s 2).1
    simp only [start,openAt];omega

theorem clock (s : Level) (r : Fin 3)
    (lo : Wave.origin s r ≤ d) (hi : d < Wave.origin s r + Eval.span s) :
    (Live.clock s d).round = r.val ∧ (Live.clock s d).tick = d-Wave.origin s r ∧
    (Live.clock s d).computing = true := by
  have small : d-Wave.origin s r < Eval.span s := by omega
  have pos : 0 < Eval.span s := by omega
  have h : d-s.compute = d-Wave.origin s r + r.val*Eval.span s := by
    unfold Wave.origin at lo ⊢;omega
  have le : s.compute ≤ d := (Nat.le_add_right _ _).trans lo
  refine ⟨?_,?_,decide_eq_true ⟨le,hi.trans_le (Wave.room s r).1⟩⟩
  · change (d-s.compute)/Eval.span s = _
    rw [h,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt small,zero_add]
  · change (d-s.compute)%Eval.span s = _
    rw [h,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]

theorem tick (s : Level) (room : 400000000 ≤ s.plan.R) (i : ℕ) (c : Option (Fin 3))
    (l : start s c ≤ d) (h : d < start s c + Pulse.fee s) :
    (visit s i).compute (Live.clock s d) = {pending := some (command s i (d-start s c) c)} := by
  let e := c.getD 2
  have ofst : openAt s e ≤ d ∧ d < openAt s e + 2*Pulse.fee s := by
    cases c <;> simp only [e,Option.getD,start] at * <;> omega
  have unit : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit;omega
  have := size s room
  unfold openAt at ofst
  obtain ⟨nr,tm,on⟩ := clock s e (d:=d) (by omega) (by omega)
  have small := e.isLt
  rw [Visit.compute]
  simp only [on,nr,tm,show (Live.clock s d).unit = Eval.unit s from rfl,
    show (visit s i).code = Pulse.fee s from rfl,decide_eq_false small.not_ge,
    Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  cases c with
  | some r =>
    change openAt s e ≤ d at l
    change d < openAt s e + _ at h
    unfold openAt at l h
    rw [ite_eq_left (by omega),show d - Wave.origin s e - (3*Eval.unit s+2) =
      d-start s (some r) by unfold start openAt;change d - _ - _ = d - (Wave.origin s e + _ + _);omega]
    rfl
  | none =>
    change openAt s e + Pulse.fee s ≤ d at l
    unfold openAt at l
    rw [ite_eq_right (by omega),ite_eq_left (by rw [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq];exact ⟨rfl,by omega⟩)]
    rw [show d - Wave.origin s e - (3*Eval.unit s+2+Pulse.fee s) = d-start s none by
      rw [start,openAt];change d - _ - _ = d - (Wave.origin s e + _ + _ + _);omega]
    rfl

end
end Gacs.Paper.Frontier.WorkBand.Banks
