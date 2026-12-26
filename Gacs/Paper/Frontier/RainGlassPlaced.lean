module

public import Gacs.Paper.Frontier.RainGlassCarry

/-! The staggered entrance samples have the required Lift layout. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}

theorem fee (s : Level) (l : Fin 3) {r : ℕ} (ok : Scale s.plan r) :
    2*s.Q + 3*(Ballot.plan s l).duration ≤ 347*s.Q :=
  (Pulse.header ok (Ballot.bankLimit l)).price

theorem podium (row : Studio j o u v₀ b) (site : i < j.s.Q)
    (n : z ≤ (Ballot.plan j.s l).duration) :
    Enter (a:=a) j o u v₀ i (Rain.turn j.s l + (2*j.s.Q+3*z))
      (bankTime (a:=a) j o u v₀ l i z) := by
  have limit := fee j.s l a.scale
  obtain ⟨lo,hi⟩ := extent j.s l
  exact (cut a j row i site _ (by omega) (by omega)).1

theorem placed : PlacedGoal := by
  intro g K a δ j o b u v₀ row l sync r ok i h
  have fit := (Header.payable j.s ok (show Slot.util < 40 by decide)).fit
  have here : i < j.s.Q := h.trans_le <|
    (Nat.mul_le_mul_right (54*j.s.P) (show checks j.s ≤ checks j.s + 8 by omega)).trans fit
  dsimp only
  rw [below,Ballot.focus,ite_eq_left (show own Header.prepared by unfold own Header.prepared;omega)]
  have entry := podium (a:=a) (l:=l) row here (Nat.zero_le _)
  exact (carry a j row l sync i here _ ⟨entry.1.le,entry.2.1⟩
    (by rw [entry.2.2.1];omega) (by rw [entry.2.2.1];omega)).2

end
end Gacs.Paper.Frontier.Cradle.Glass

