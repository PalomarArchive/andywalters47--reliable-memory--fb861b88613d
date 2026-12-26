module

public import Gacs.Paper.Frontier.ChargeWriter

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

variable (b : Zone j o lo hi pivot α β)
open Live.Protection
include b
theorem outputOps (r : Fin 3) :
    runs a j o lo hi (printFrom j.s r) (printFrom j.s r + Pulse.fee j.s)
      (accepts a j (printFrom j.s r) (Slot.vote r.val) (stagePin j.s r)) := by
  intro i on q v l h call first last
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  have p := paidOps a j b (p:=r) i on q v l h call (by omega) (by omega)
  rw [writing first,assignTo] at p
  exact p

theorem sendStep {r : Fin 3} (on : i < j.s.Q) (l : lo < q) (h : v ≤ hi)
    (call : PhysicalRead j.A (point j o i) q v)
    (first : printFrom j.s r ≤ heightAt j o i q)
    (last : heightAt j o i q < printFrom j.s r + 2*j.s.Q) :
    EffectAt a j o i q v (stagePin j.s r (heightAt j o i q) i) := by
  have m := outputOps a j b r i on q v l h call first
    (last.trans_le (Nat.add_le_add_left ((sequence _ r).pay.le) _))
  rw [accepts,Syntax.execute,show (Header.atLevel j.s (Slot.vote r.val)).N = j.s.Q from rfl,
    ite_eq_left (show heightAt j o i q-printFrom j.s r < 2*j.s.Q by omega)] at m
  exact m

theorem stableResult (on : i < j.s.Q) (r : Fin 3) :
    Loading.Serving.fixed j o lo hi i (printFrom j.s r) (printFrom j.s r + 2*j.s.Q)
      (Loading.Serving.pin j (Live.low resultSlot)) := by
  intro q v l h call first last
  have y := sendStep a j b on l h call first last
  rw [stageAction] at y
  exact unchangedAt a j y (Or.inl (by decide)) ⟨rfl,rfl,by rw [Parity.other _ (by decide)]⟩

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
