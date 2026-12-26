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

abbrev Working {D : Design} {δ : ℝ} (j : Stage D δ) (o : ℤ) (lo hi : Time) (pivot : ℕ) (r : Fin 3) :=
  Zone j o lo hi pivot (openAt j.s r) (openAt j.s r + 2 * Pulse.fee j.s)

variable (b : Working j o lo hi pivot r)

include b
theorem depositHeader (x : Ten.Input j.U.S) (data : ∀ i < Banks.stem j.s, ∀ t ∈ Set.Icc lo hi,
    heightAt j o i t + 1 = Banks.openAt j.s r + 2*j.s.Q →
    Caller.Field.terminal a.frame j.n (j.h (point j o (i+1)) t) = bodyBit a j x i) :
    staged a j o lo hi (start j.s (some r)) (bodyBit a j x) := by
  intro i ok
  have on := ok.trans_le (covered a j)
  let d := start j.s (some r)
  have low : openAt j.s r = d := rfl
  have sz := (stages j.s).1
  have := Crossing.relative j.s
  have fee : 2*j.s.Q ≤ Pulse.fee j.s := by simp only [Pulse.fee,Visit.code];omega
  let endTime := d + 2*j.s.Q - 1
  have rel : d + 2*j.s.Q = endTime+1 := by unfold endTime;omega
  have left : d ≤ endTime := by omega
  change row a j o lo hi (d+2*j.s.Q) _ _ = _
  rw [rel]
  obtain ⟨q,v,startQ,endV,call,age,w⟩ := riseAt a j b (d:=endTime) on
    (show own Header.prepared by unfold own Header.prepared; decide) (by omega) (by omega)
  have begin : start j.s (some r) ≤ heightAt j o i q := age.symm ▸ left
  have stop : heightAt j o i q < start j.s (some r) + 2*j.s.Q := by rw [age];exact rel.symm ▸ Nat.lt_succ_self _
  have delivered := prepareAt a j b (some r) on startQ endV call begin stop
  rw [w,delivered _ (by unfold own Header.prepared; decide) rfl rfl]
  simp [prep,command,Syntax.prepareNarrow,Syntax.stop,Syntax.preparedBit,
    Scope.number,Parity.written,← show stem j.s = Desk.stem Access.fixed j.s from rfl]
  by_cases bit : i < stem j.s
  · have z := seenAt a j b on startQ endV call
    have p := z.next ((Nat.succ_le_of_lt bit).trans_lt (interior a j))
    rw [ite_eq_left bit,actBit]
    exact (cpt _ p.1).trans (p.2.trans (data i bit
      _ ⟨startQ.le,call.before.le.trans endV⟩ (by rw [age];omega)))
  rw [ite_eq_right bit,actBit]
  exact (pad a j x (Nat.le_of_not_gt bit)).symm


theorem writeBody (x : Ten.Input j.U.S) (header : staged a j o lo hi (start j.s (some r)) (bodyBit a j x)) :
    stripe a j (Slot.vote r.val) (row a j o lo hi (openAt j.s r + Pulse.fee j.s)) =
      (packet a j).code.encode (Cycle.Deposit.body a j (false,j.U.Tr x)) := by
  exact writeSeries a j b (d:=openAt j.s r) (l:=slot (some r)) (f:=bodyBit a j x)
    (slotBound (some r)) le_rfl (by omega) (commission a j b (some r)) header

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
