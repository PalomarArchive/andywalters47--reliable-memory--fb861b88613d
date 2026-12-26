module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.BankMounted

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

def stem (s : Level) := Desk.stem Access.fixed s

theorem covered : checks j.s * (54*j.s.P) ≤ j.s.Q :=
  (Nat.mul_le_mul_right _ (Nat.le_add_right (checks j.s) 8)).trans (Height.header j.s a.scale)

theorem space : stem j.s + 1 ≤ checks j.s * (54*j.s.P) := a.space j.n

theorem interior : stem j.s < j.s.Q := (space a j).trans (covered a j)

theorem headerBit (z : Sample) (writer : Writer) (pos : Fin z.trailer) :
    ∃ idx : Fin z.q, 1+idx.val = pos.val+1 ∧ Desk.answer writer z idx =
      Desk.header z (Desk.answer writer z) (Fin.castAdd 1 pos) := by
  have fee := narrow_room z
  exact ⟨⟨pos.val,by omega⟩,Nat.add_comm _ _,rfl⟩


variable {x : Ten.Input j.U.S}
open Finish

def bodyBit (x : Ten.Input j.U.S) (i : ℕ) :=
  Upper.readBit (Desk.narrow (s:=j.s) (a:=Ribbon.Solo j.s) (false,j.U.Tr x)) i

theorem pad (x : Ten.Input j.U.S) (past : stem j.s ≤ i) :
    bodyBit a j x i = false := by
  let z := Binary.width j.s.next+(Ribbon.Solo j.s).utility
  have w : z ≤ i := past
  unfold bodyBit Upper.readBit
  by_cases c : i < z+1
  · rw [dite_eq_left c]
    have eq : (⟨i,c⟩ : Fin (z+1)) = Fin.natAdd z (0:Fin 1) :=
      Fin.ext (by simp;omega)
    rw [eq,Desk.narrow,Fin.append_right]
  exact dite_eq_right c

theorem cpt (z : Ten.Input View) (live : (z.side true).head.live = true) :
    operand z (some true,Live.Ribbon.cpt) = (z.side true).bit := by
  simp only [operand,absent,Option.any,live,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl

include b

theorem oldTerminal (clean : j.proper x) (data : Feeds j o lo hi r x)
    (date : q ∈ Set.Icc lo hi) (before : start j.s (some r) ≤ heightAt j o i q)
    (after : heightAt j o i q < start j.s (some r)+2*j.s.Q)
    (bit : i < stem j.s) :
    Caller.Field.terminal a.frame j.n (j.h (point j o (i+1)) q) = bodyBit a j x i := by
  have w : 4*Eval.unit j.s ≤ Eval.span j.s := by unfold Eval.unit;omega
  have h := size j.s b.room
  simp only [start,openAt] at before after
  obtain ⟨g,hg⟩ := b.cutAt (bit.trans (interior a j)) date (r:=r) (by omega) (by omega)
  obtain ⟨idx,place,wrote⟩ := headerBit (message a.design.toTower j.n x)
    (machine (Live.Recover.Receiver.literal 305 128)) ⟨i,bit⟩
  have e := g.answer (sized a) data idx
  rw [hg,place,←j.gridline,wrote] at e
  have hh := terminalScan _ _ _ e
  have n : i < stem j.s + 1 := by omega
  have get (w : Strong.Word (stem j.s+1)) : w (Fin.castAdd 1 ⟨i,bit⟩) = Upper.readBit w i := by
    rw [Upper.readBit,dite_eq_left n];rfl
  exact hh.trans ((get (Finish.projected a j x)).trans
    (congrArg (fun w => Upper.readBit w i) (Finish.forecast a j clean)))

theorem written (clean : j.proper x) (data : Feeds j o lo hi r x) :
    staged a j o lo hi (start j.s (some r)) (bodyBit a j x) := by
  intro i ok
  have on := ok.trans_le (covered a j)
  let d := start j.s (some r)
  have low : j.s.compute ≤ d := (paid j.s b.room (some r)).1
  have high : d + Pulse.fee j.s ≤ j.s.process :=
    (Nat.le_add_right _ _).trans (paid j.s b.room (some r)).2
  have sz := (stages j.s).1
  have := Crossing.relative j.s
  have fee : 2*j.s.Q ≤ Pulse.fee j.s := by simp only [Pulse.fee,Visit.code];omega
  let endTime := d + 2*j.s.Q - 1
  have rel : d + 2*j.s.Q = endTime+1 := by unfold endTime;omega
  have left : d ≤ endTime := by omega
  change row a j o lo hi (d+2*j.s.Q) _ _ = _
  rw [rel]
  obtain ⟨q,v,startQ,endV,call,age,w⟩ := justAfter a j b (d:=endTime) on
    (show own Header.prepared by unfold own Header.prepared; decide) (by omega) (by omega)
  have begin : start j.s (some r) ≤ heightAt j o i q := age.symm ▸ left
  have stop : heightAt j o i q < start j.s (some r) + 2*j.s.Q := by rw [age];exact rel.symm ▸ Nat.lt_succ_self _
  have delivered := preparedCall a j b (some r) on startQ endV call begin stop
  rw [w,delivered _ (by unfold own Header.prepared; decide) rfl rfl]
  simp [prep,command,Syntax.prepareNarrow,Syntax.stop,Syntax.preparedBit,
    Scope.number,Parity.written,← show stem j.s = Desk.stem Access.fixed j.s from rfl]
  by_cases bit : i < stem j.s
  · have z := observed a j b on startQ endV call
    have p := z.next ((Nat.succ_le_of_lt bit).trans_lt (interior a j))
    rw [ite_eq_left bit,actBit]
    exact (cpt _ p.1).trans (p.2.trans (oldTerminal a j b clean data
      ⟨startQ.le,call.before.le.trans endV⟩ begin stop bit))
  rw [ite_eq_right bit,actBit]
  exact (pad a j x (Nat.le_of_not_gt bit)).symm

theorem ballot (clean : j.proper x) (data : Feeds j o lo hi r x) (z : Bool) :
    stripe a j (Slot.vote r.val) (row a j o lo hi
      (start j.s (some r)+Pulse.fee j.s)) =
      (packet a j).code.encode (Cycle.Deposit.body a j (z,j.U.Tr x)) :=
  by
    have eq := wrote a j b (c:=some r) (f:=bodyBit a j x) (written a j b clean data)
    have p : group a j (bodyBit a j x) = Cycle.Deposit.body a j (z,j.U.Tr x) := by
      unfold group bodyBit Cycle.Deposit.body Ribbon.scalarInput Ribbon.scalarWord
      rfl
    rw [p] at eq
    exact eq

end
end Gacs.Paper.Frontier.WorkBand.Banks
