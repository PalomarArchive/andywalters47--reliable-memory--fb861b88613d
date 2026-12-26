module

public import Gacs.Paper.Frontier.BankRefresh
public import Gacs.Paper.Frontier.RecoverPending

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

/-- Absolute boundaries of the three physical §19.11 intervals. -/
def opened (s : Level) := Protection.begin (visit s 0)
def spanOf (s : Level) := (visit s 0).passCost
def enter (s : Level) (r : Fin 3) := opened s + r.val * spanOf s
def duplex (s : Level) (r : Fin 3) := enter s r + startArgs (visit s 0)
def fetch (s : Level) (r : Fin 3) := enter s r + readStart (visit s 0)
def reduceAt (s : Level) (r : Fin 3) := enter s r + gateStart (visit s 0)
def printFrom (s : Level) (r : Fin 3) := enter s r + afterRead (visit s 0)
def leave (s : Level) (r : Fin 3) := enter s r + spanOf s
def turn (s : Level) (r : Fin 3) (d i : ℕ) :=
  passWire (stem s) Recover.Receiver.program (visit s i) r.val (d-enter s r)

structure Sequence (s : Level) (r : Fin 3) : Prop where
  start : s.compute ≤ s.process
  active : s.process ≤ opened s
  inTime : opened s ≤ enter s r
  copying : enter s r + (visit s 0).gap < duplex s r
  dormant : duplex s r ≤ fetch s r
  haveRead : fetch s r + Pulse.fee s = reduceAt s r
  waiting : reduceAt s r < printFrom s r
  write : printFrom s r + Pulse.fee s = leave s r
  endTime : leave s r ≤ Crossing.first s
  combine : Crossing.first s ≤ Crossing.tallyAt s
  full : Crossing.tallyAt s < endAt (visit s 0)
  pay : 2*s.Q < Pulse.fee s
  pos : 0 < s.Q

theorem sequence (s : Level) (r : Fin 3) : Sequence s r := by
  have pos := (stages s).1
  have rel := Crossing.relative s
  have last : Crossing.first s = opened s + 3 * spanOf s := rfl
  have endAt' : endAt (visit s 0) = Crossing.commitAt s := rfl
  constructor
  · have := stages s;omega
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · unfold duplex startArgs
    change enter s r + _ < enter s r + ((visit s 0).gap + s.Q)
    omega
  · unfold fetch duplex readStart;omega
  · unfold fetch reduceAt gateStart Pulse.fee
    rw [Nat.add_assoc]
    rfl
  · unfold reduceAt printFrom gateStart readStart afterRead
    change enter s r + _ < enter s r +
      (startArgs _ + _ + (60*s.Q + _) + _ + (20*s.Q + _))
    omega
  · unfold printFrom leave spanOf afterRead startArgs Visit.passCost
    have c : Pulse.fee s = (visit s 0).code := rfl
    rw [c];omega
  · rw [last];unfold leave enter
    have m := Nat.mul_le_mul_right (spanOf s) (show r.val + 1 ≤ 3 from r.isLt)
    rw [Nat.add_mul,one_mul] at m;omega
  · omega
  · omega
  · change 2*s.Q < (305+42)*s.Q;omega
  · omega

theorem running (l : enter s r ≤ d) (h : d < leave s r) :
    Banks.branch s i d = turn s r d i := by
  have first : d-opened s < 3*spanOf s := by
    have m := (sequence s r).endTime
    change leave s r ≤ opened s + 3*spanOf s at m
    have := (sequence s r).inTime
    omega
  have e : d-opened s = (d-enter s r)+r.val*spanOf s := by unfold enter at *;omega
  have short : d-enter s r < spanOf s := by unfold leave at h;omega
  have c : d-opened s < 3*(visit s i).passCost := first
  unfold Banks.branch Protection.branch
  change (if d - opened s < 3 * (visit s i).passCost then _ else _) = _
  rw [ite_eq_left c]
  change passWire (stem s) _ _ ((d-opened s)/spanOf s) ((d-opened s)%spanOf s) = _
  rw [e,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt short,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt short]
  rfl

include b in
theorem service {p : Fin 3} :
    runs a j o lo hi (enter j.s p) (leave j.s p) (turn j.s p) := by
  intro i on q v l h call left right
  have bill := sequence j.s p
  rw [←running left right]
  exact late a j b on l h call (bill.inTime.trans left)
    (right.trans_le (bill.endTime.trans (bill.combine.trans bill.full.le)))

theorem terminal {r y : Fin 3} (h : leave s r ≤ d)
    (e : d < leave s y) : r ≠ y := by
  rintro rfl
  exact h.not_gt e

end
end Gacs.Paper.Frontier.WorkBand.Banks
