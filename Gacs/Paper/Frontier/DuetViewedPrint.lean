module

public import Gacs.Paper.Frontier.DuetOpenPrintGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

/-- Up to the last three dwells use the paid strip. At the end
combine the capture's backward guard and the selected forward one. -/
theorem viewedPrint (e : j.Task) (arc : PaidArc e j.s.next.high)
    (on : i < j.s.Q) (clear : Fourteen.guard j.M j.h (Nineteen.place j.s e.x i) e.u true)
    (inside : e.u ≤ v+j.s.next.high) (floor : 2*j.s.high ≤ v) (finish : v ≤ e.u) :
    viewed j.A (pitch j e.x i) v := by
  by_cases early : v+3*j.s.high ≤ e.u
  · have search : Search j.s j.L j.h (Nineteen.place j.s e.x i) v v :=
      ⟨arc v early inside i on,floor,le_self_add⟩
    exact j.see search (by simp [pitch]) le_rfl le_rfl
  have highV := not_le.mp early
  intro q past fromQ
  change v < q+j.s.high at fromQ
  have late : j.s.high < q := by rify at fromQ floor ⊢;linarith only [fromQ,floor]
  have good : Fourteen.guard j.M j.h (Nineteen.place j.s e.x i) q true := by
    apply Fourteen.cover
    rintro t low high ⟨z,side,bad⟩
    change q < t+4*j.s.high at low
    change t ≤ q+3*j.s.high at high
    have span : |z-Nineteen.place j.s e.x i| ≤ 5*(j.s.B:ℤ) := by
      rw [Ten.in_I] at side
      simp only [ite_true,show j.M.B = j.s.B from rfl] at side
      rw [abs_le]
      omega
    have point : z ∈ Ten.I j.s.next.B e.x false :=
      test_band on (y:=Nineteen.place j.s e.x i) (by simp) span
    by_cases dt : t ≤ e.u
    · have fee : 18*j.s.high ≤ Fifteen.splitT Fifteen.paidIsland j.s.high := by
        have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
        have b : Twelve.p₂ = 2838 := rfl
        rw [Fifteen.splitT,tau,p,b,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
      apply e.before.1.2.1 z point t (dt.trans le_self_add) _ bad
      apply lt_of_lt_of_le _ (add_le_add_right fee t)
      have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
      rify at low highV fromQ pos ⊢;linarith only [low,highV,fromQ,pos]
    exact clear e.u le_rfl le_self_add t
      ⟨(not_le.mp dt).trans_le le_self_add,high.trans (add_le_add_left (past.trans finish) _)⟩ ⟨z,side,bad⟩
  exact ⟨⟨fun _ low => (late.not_ge low).elim,fun _ => good⟩,good⟩

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

