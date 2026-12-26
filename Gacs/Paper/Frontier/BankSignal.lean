module

public import Gacs.Paper.Frontier.BankWire
public import Gacs.Paper.Frontier.BankBody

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

def impulse (s : Level) (z : Bool) (i : ℕ) :=
  if i = Banks.stem s then z else false

include b
theorem sent :
    staged a j o lo hi (start j.s none) (impulse j.s (Banks.draw a j o lo hi)) := by
  intro i ok
  have on := ok.trans_le (covered a j)
  have low := span j.s b.room
  have sz := (stages j.s).1
  have := Crossing.relative j.s
  let d := through j.s - 1
  have rel : through j.s = d+1 := by unfold d through;omega
  change row a j o lo hi (through j.s) _ _ = _
  rw [rel]
  obtain ⟨q,v,l,h,call,age,w⟩ := justAfter a j b (d:=d) on
    (show own Header.prepared by unfold own Header.prepared;decide)
    (by unfold through at rel;omega) (by omega)
  have begin : start j.s none ≤ heightAt j o i q := by unfold through at rel;omega
  have stop : heightAt j o i q < through j.s := by omega
  have served := preparedCall a j b none on l h call begin stop
  rw [w,served _ (by unfold own Header.prepared;decide) rfl rfl]
  have eq : (prep j.s none (heightAt j o i q) i).action Header.prepared =
      if i = Banks.stem j.s then Systematic.forward i else .fill false := by
    simp [prep,command,Syntax.prepareNarrow,Scope.number,Orders.act,Syntax.stop,Banks.stem]
    split_ifs <;> rfl
  rw [eq,impulse]
  split
  · exact (heard a j b on l h call).trans (wired a j b on
      ⟨l.le,call.before.le.trans h⟩ (by unfold through at rel;omega) stop)
  rfl

theorem burst :
    stripe a j drawSlot (row a j o lo hi (start j.s none+Pulse.fee j.s)) =
      (packet a j).code.encode (group a j (impulse j.s (Banks.draw a j o lo hi))) :=
  wrote a j b (c:=none) (sent a j b)

end
end Gacs.Paper.Frontier.WorkBand.Banks
