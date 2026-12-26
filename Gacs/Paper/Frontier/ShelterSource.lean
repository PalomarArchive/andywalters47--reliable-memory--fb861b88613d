module

public import Gacs.Paper.Frontier.ShelterHold

/-! Every intact block has already recovered well before the
distributed read. The reset of that block always follows both slots. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

namespace Record
variable (p : Record e r) (d : Bool)

theorem spaced (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R) (d : Bool) :
    beginRound s r + 2*(347*s.Q) ≤ slotStart s r d ∧
    slotStart s r d+347*s.Q ≤ resetAge s r := by
  let x : Live.Visit := ⟨s,0,305⟩
  have cost : 6*x.legalPeriod+5*x.code+6*s.Q ≤ Eval.unit s :=
    (x.phase (le_trans (show Live.calendarFee 305 ≤ 400000000 by decide) room)).1
  have fee : Live.Systematic.pre x r.val ≤ 6*x.legalPeriod := by
    unfold Live.Systematic.pre;split <;> omega
  have len : x.code = 347*s.Q := rfl
  change Wave.origin s r+Eval.unit s-2*s.Q + 2*(347*s.Q) ≤
      Wave.origin s r+Eval.unit s+Live.Systematic.pre x r.val+(if d then 4 else 2)*x.code ∧
    Wave.origin s r+Eval.unit s+Live.Systematic.pre x r.val+(if d then 4 else 2)*x.code+
      347*s.Q ≤ Wave.origin s r+2*Eval.unit s
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

theorem margin (i : ℕ) (on : i < j.s.Q) : heightAt j e.x i p.a + 7000 < slotStart j.s r d := by
  have size := p.core.size
  have site : p.i < j.s.Q := Nat.lt_of_succ_lt p.core.inner.2
  have di : heightAt j e.x i p.a ≤ heightAt j e.x p.i p.a + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.a ⟨le_rfl,p.within.2.1.le⟩).2.1 site i on (by omega) (by omega)
  rw [p.early] at di
  have := (spaced j.s r p.run.passage.room d).1
  omega
end Record

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
