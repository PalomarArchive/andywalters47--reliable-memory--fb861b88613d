module

public import Gacs.Paper.Frontier.BankJoin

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

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}

/-- The installed rule on a surviving, two-feed passage. All addresses
use the same pre-tally snapshot and the original held draw. -/
theorem proved : Target := by
  intro g K a δ j o lo hi pivot x line data clean old alive
  have keep : (WorkBand.issued a j x).kind ≠ .vac := by
    rw [Finish.issuedExact a j clean];exact alive
  have physical := Crossing.proved a j line data (.inr keep)
  dsimp only at physical
  rw [decide_eq_false old] at physical
  obtain ⟨arm,⟨q,dt,av⟩,op⟩ := physical
  refine ⟨fun _ t fit => accepted a j line clean data arm t fit,?_⟩
  intro t clip cap
  exact carried a j (accepted a j line clean data arm dt av) ((op old q dt av).2 t clip cap)

#print axioms proved

end
end Gacs.Paper.Frontier.WorkBand.Banks
