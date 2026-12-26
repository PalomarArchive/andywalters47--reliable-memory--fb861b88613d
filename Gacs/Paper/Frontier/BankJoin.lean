module

public import Gacs.Paper.Frontier.BankValue
public import Gacs.Paper.Frontier.DepositSplit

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

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}

theorem observedBit (l : ℕ) (p : Place j.s) (k : Digit j.s a.degree) :
    (Crossing.memory a j o (column p k) t).narrow (Slot.box l (upper p)) =
      atBit a j p k (rail a j o t l) := by
  rw [observedRail,test]
  rfl

theorem joinBit (z : j.U.S) (p : Place j.s) (k : Digit j.s a.degree) :
    atBit a j p k ((packet a j).code.encode (Ribbon.scalarInput j.s a.degree z)) =
      (atBit a j p k ((packet a j).code.encode (Cycle.Deposit.body a j z)) ^^
       atBit a j p k ((packet a j).code.encode (Cycle.Deposit.pulse a j z))) :=
  Cycle.Deposit.joined a j z p (finProdFinEquiv ((0:Fin 1),k))

/-- One observation. The bit equality itself uses only this pitch,
its marked bit and the three pulse operands, and actual carriage. -/
theorem combine (y : Memory) (bit m p : Bool)
    (first : y.narrow (Slot.box markedSlot bit) = m)
    (later : ∀ r : Fin 3, y.narrow (Slot.box (Slot.vote r.val) bit) = p) :
    Crossing.expected false y bit = (m ^^ p) := by
  simp only [Crossing.expected,Bool.false_eq_true,ite_false,first,Live.elect,later]
  cases p <;> rfl

theorem carried {z : j.U.S} (facts : present a j o q z) (back : Crossing.carried a j o t q false) :
    Ribbon.encoded (p:=a.frame) (n:=j.n) a.scale (block j.s j.L j.h o t) z := by
  apply (printedRail a j z).mpr
  apply sameDigits
  intro p k
  rw [joinBit]
  refine (back (column p k) (below a j p k) (upper p)).trans ?_
  apply combine
  · rw [observedBit,facts.1]
  intro r
  rw [observedBit,facts.2 r]

#print axioms carried

end
end Gacs.Paper.Frontier.WorkBand.Banks
