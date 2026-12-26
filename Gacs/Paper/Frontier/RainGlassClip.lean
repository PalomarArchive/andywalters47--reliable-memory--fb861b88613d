module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Frontier.RainGlassFill
public import Gacs.Paper.Frontier.RainGlassWindow

/-! Every ordinary live switch implements the literal on the exact local input, on every addressable bit and all zero padding. -/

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

theorem clipped : ClipGoal := by
  intro g K a δ j x q t step old alive earlier y
  obtain ⟨aux,adv,⟨head,banked⟩,bits⟩ :=
    Caller.Field.fullStep (n:=j.n) a step.called alive earlier
  have same : y.center.old = Caller.bank a.frame j.n (j.h x q) := banked
  refine ⟨head.trans (by rw [same];rfl),color a.frame j.n (readAt a j x q) old,same,
    aux,adv,?_⟩
  funext k
  rcases lt_or_ge k Live.Ribbon.count with small|large
  · exact bits k small
  apply (fill a.frame j.n (j.h x t) k large).trans
  symm
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ (.inr (.inr (by unfold Live.Ribbon.count at large; omega)))]
  exact unallocated _ _ large

end
end Gacs.Paper.Frontier.Cradle.Glass

