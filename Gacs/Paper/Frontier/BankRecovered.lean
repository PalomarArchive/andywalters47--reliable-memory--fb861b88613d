module

public import Gacs.Paper.Frontier.BankWord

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
theorem readExact {q : Level} {r : ℕ} (ok : Scale q.plan r) (budget : Ribbon.Room q r)
    (X : Parity.Trace) (u : Bool) (h : Single.readJob q X)
    (paid : Single.saved q r (X 0) = Single.coded (s:=q) ok u) :
    Single.bit q X = u := by
  have near : apart 4 (Single.saved q r (X 0)) (Single.coded (s:=q) ok u) := by
    rw [paid]
    exact nearby _
  exact (Single.readBack ok budget h).trans
    (Single.extracted (s:=q) (x:=X 0) (b:=u) ok budget near)

variable (arm : Crossing.received a j o lo hi false)
include b arm

theorem storedDraw (r : Fin 3) :
    Single.saved j.s a.degree (row a j o lo hi (lit j.s r)) =
      Single.coded (s:=j.s) a.scale (Banks.draw a j o lo hi) :=
  oneWord a j (Banks.draw a j o lo hi) (row a j o lo hi (lit j.s r)) ((copyStripe a j b arm r).trans (firstDraw a j b))

theorem recoveredDraw (r : Fin 3) :
    row a j o lo hi (masked j.s r) (Banks.stem j.s) (Live.low resultSlot) =
      Banks.draw a j o lo hi := by
  have p := readExact (q:=j.s) a.scale (a.headerWidth j.n)
    (series a j o lo hi (lit j.s r)) (Banks.draw a j o lo hi)
    (playing a j b r) (storedDraw a j b arm r)
  have last : (Single.lastPin j.s).val = Banks.stem j.s := rfl
  unfold Single.bit series Loading.Serving.trace at p
  rw [last] at p
  unfold row masked ranCost
  exact p

end
end Gacs.Paper.Frontier.WorkBand.Banks
