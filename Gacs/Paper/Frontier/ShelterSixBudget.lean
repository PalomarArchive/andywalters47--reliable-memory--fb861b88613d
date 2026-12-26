module

public import Gacs.Paper.Frontier.ShelterSixGoal

/-! Both ends of each §19.11 reservation are paid by the actual
calendar at setup 305. The closing gap is left intact. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
namespace Six
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

theorem priced (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R) (size : 100000000000 ≤ s.Q) :
    s.compute ≤ start s r ∧ start s r + 7000 < stop s r ∧ stop s r + 100*s.Q ≤ s.growing := by
  have total := (localVisit s 0).inTime (Loading.paid 0 room)
  have third := Nat.mul_le_mul_right (localVisit s 0).passCost (show r.val ≤ 2 by omega)
  have cost : 120*s.Q ≤ (localVisit s 0).passCost := by
    unfold Live.Visit.passCost Live.Visit.gap localVisit
    dsimp only
    omega
  have past : s.compute ≤ s.process := Nat.le_add_right _ _
  change s.process + ((localVisit s 0).refreshCost + 3*(localVisit s 0).passCost +
    2*(120*s.Q) + 181*s.Q) ≤ s.growing at total
  unfold start active stop untilEnd first
  rw [show (localVisit s 0).gap = 120*s.Q from rfl]
  omega

theorem between (s : Level) (size : 100000000000 ≤ s.Q) (order : r < k) :
    stop s r + 124000002 < start s k := by
  have later := Nat.mul_le_mul_right (localVisit s 0).passCost (show r.val+1 ≤ k.val from order)
  rw [Nat.add_mul,one_mul] at later
  unfold start active stop untilEnd first
  rw [show (localVisit s 0).gap = 120*s.Q from rfl]
  omega

theorem prior (s : Level) (r k : Fin 3) (size : 100000000000 ≤ s.Q) :
    endRound s r + 124000002 < start s k := by
  have limit := (Wave.room s r).1
  unfold endRound start active first
  rw [show (localVisit s 0).gap = 120*s.Q from rfl]
  omega

theorem gates (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R) (r : Fin 3) :
    ∃ a b, Pitches e i t r a b := by
  obtain ⟨lo,middle,hi⟩ := priced j.s r room z.core.size
  obtain ⟨x,p⟩ := z.pass room lo (by omega)
  obtain ⟨y,q⟩ := z.pass (n:=stop j.s r) room (by omega) (by omega)
  exact ⟨x,y,p,q,p.ordered q (by omega)⟩
#print axioms gates

end Six
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
