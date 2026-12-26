module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.BankLine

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

/-- Lowest systematic rail at the exact Rand offset. -/
theorem recoverBit (x : Plane) (l : ℕ) (f : ℕ → Bool)
    (eq : stripe a j l x = (packet a j).code.encode (group a j f)) :
    x (Banks.stem j.s) (Live.low l) = f (Banks.stem j.s) := by
  let t : Ribbon.Index j.s a.degree :=
    ⟨Banks.stem j.s,by rw [Height.width j.s a.scale];exact space a j⟩
  let p := Ribbon.cell t
  let r := Fin.castAdd 8 p.1
  have m := test a j x l r p.2
  rw [eq] at m
  have len : column r p.2 = t.val := by
    have e := congrArg Fin.val (finProdFinEquiv.apply_symm_apply t :
      finProdFinEquiv p = t)
    change 54*j.s.P*p.1.val+p.2.val = t.val
    rw [←Height.width j.s a.scale,Nat.add_comm]
    exact e
  have low : upper r = false := by
    rw [Banks.upper,decide_eq_true (show r.val < checks j.s from p.1.isLt)];rfl
  rw [len,low] at m
  have h := congrFun (congrFun (RS.Stripes.systematic (degree j.s a.degree)
    (Header.identity (checks j.s) 1) (header_room j.s a.scale) (group a j f) 0) p.1) p.2
  refine m.symm.trans (h.trans ?_)
  exact Ribbon.point_pins (s:=j.s) (r:=a.degree) (fun i => f i.val) t

variable {x : Ten.Input j.U.S}
include b
theorem exactToss (clean : j.proper x) (data : Two j o lo hi x) :
    Finish.toss a j o lo hi = Banks.draw a j o lo hi := by
  let i := Banks.stem j.s
  have body := recoverBit a j _ _ _ (firstHold a j b clean data)
  have pulse := recoverBit a j _ _ _ (firstDraw a j b)
  rw [pad a j x le_rfl] at body
  rw [impulse,ite_eq_left rfl] at pulse
  have term : Finish.toss a j o lo hi = (atProcess a j o lo hi i (Live.low Slot.hold) ^^
      atProcess a j o lo hi i (Live.low drawSlot)) := by
    rw [atProcess,rowOn a j (show own (Live.low Slot.hold) by unfold own;decide),
      rowOn a j (show own (Live.low drawSlot) by unfold own;decide)];rfl
  unfold i at term
  rw [term,body,pulse,Bool.false_xor]

end
end Gacs.Paper.Frontier.WorkBand.Banks
