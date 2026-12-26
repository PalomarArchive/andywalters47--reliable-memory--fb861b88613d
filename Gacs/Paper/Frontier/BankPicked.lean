module

public import Gacs.Paper.Frontier.BankLookup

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

open Live.Recover
variable (arm : Crossing.received a j o lo hi false)
include b arm

theorem copyStripe (r : Fin 3) :
    stripe a j Slot.buffer (row a j o lo hi (lit j.s r)) =
      stripe a j drawSlot (atProcess a j o lo hi) := by
  apply sameStripe
  intro i on bit
  have n := finished a j r
  have w := sequence j.s r
  have lim : lit j.s r ≤ leave j.s r :=
    (Nat.le_add_right (lit j.s r) (3*ranCost j.s)).trans n.2.2.2
  exact onBuffer a j b arm r true n.1 (lim.trans (w.endTime.trans w.combine))
    (fun h => by contradiction) (fun _ => lim) on bit

end
end Gacs.Paper.Frontier.WorkBand.Banks
