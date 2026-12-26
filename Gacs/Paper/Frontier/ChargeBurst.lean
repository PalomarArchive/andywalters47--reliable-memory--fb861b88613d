module

public import Gacs.Paper.Frontier.ChargeRelay

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

variable (b : Working j o lo hi pivot 2)
include b
theorem preparedDraw :
    staged a j o lo hi (start j.s none) (impulse j.s (Banks.draw a j o lo hi)) := by
  intro i ok
  have on := ok.trans_le (covered a j)
  have low : openAt j.s 2 ≤ start j.s none := Nat.le_add_right _ _
  have upper : through j.s ≤ openAt j.s 2 + 2*Pulse.fee j.s := by
    unfold through start
    simp only [Pulse.fee,Visit.code]
    omega
  have sz := (stages j.s).1
  have := Crossing.relative j.s
  let d := through j.s - 1
  have rel : through j.s = d+1 := by unfold d through;omega
  change row a j o lo hi (through j.s) _ _ = _
  rw [rel]
  obtain ⟨q,v,l,h,call,age,w⟩ := riseAt a j b (d:=d) on
    (show own Header.prepared by unfold own Header.prepared;decide)
    (by unfold through at rel;omega) (by omega)
  have begin : start j.s none ≤ heightAt j o i q := by unfold through at rel;omega
  have stop : heightAt j o i q < through j.s := by omega
  have served := prepareAt a j b none on l h call begin stop
  rw [w,served _ (by unfold own Header.prepared;decide) rfl rfl]
  have eq : (prep j.s none (heightAt j o i q) i).action Header.prepared =
      if i = Banks.stem j.s then Systematic.forward i else .fill false := by
    simp [prep,command,Syntax.prepareNarrow,Scope.number,Orders.act,Syntax.stop,Banks.stem]
    split_ifs <;> rfl
  rw [eq,impulse]
  split
  · exact (ear a j b on l h call).trans (toPin a j b on
      ⟨l.le,call.before.le.trans h⟩ (by unfold through at rel;omega) stop)
  rfl

theorem writeDraw :
    stripe a j drawSlot (row a j o lo hi (start j.s none+Pulse.fee j.s)) =
      (packet a j).code.encode (group a j (impulse j.s (Banks.draw a j o lo hi))) :=
  by
    have l : openAt j.s 2 ≤ start j.s none := Nat.le_add_right _ _
    exact writeSeries a j b (d:=start j.s none) (l:=slot none)
      (f:=impulse j.s (Banks.draw a j o lo hi)) (slotBound none)
      l (by simp only [start];omega) (commission a j b none) (preparedDraw a j b)

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
