module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.BankObserver
public import Gacs.Paper.Frontier.BankVertex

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

variable (clean : j.proper x) (data : Two j o lo hi x)
include b clean data

/-- All three pulses are true re-encodings of one retained bit.
The marks are a separate coded word, even at a malformed raw pulse. -/
theorem pulseBank (arm : Crossing.received a j o lo hi false)
    (dt : t ∈ Set.Icc lo hi) (av : Crossing.available a j o t) (r : Fin 3) :
    rail a j o t (Slot.vote r.val) = (packet a j).code.encode
      (Cycle.Deposit.pulse a j (Finish.toss a j o lo hi,j.U.Tr x)) := by
  have q : group a j (impulse j.s (Banks.draw a j o lo hi)) =
      Cycle.Deposit.pulse a j (Finish.toss a j o lo hi,j.U.Tr x) := by
    rw [exactToss a j b clean data]
    rfl
  rw [savedBallot a j b r dt av,voted a j b arm r,q]

theorem accepted (arm : Crossing.received a j o lo hi false)
    (dt : t ∈ Set.Icc lo hi) (av : Crossing.available a j o t) :
    present a j o t (Finish.toss a j o lo hi,j.U.Tr x) :=
  ⟨bodyBank a j b arm clean data dt av, pulseBank a j b clean data arm dt av⟩

#print axioms bodyBank
#print axioms pulseBank

end
end Gacs.Paper.Frontier.WorkBand.Banks
