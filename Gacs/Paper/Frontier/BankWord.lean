module

public import Gacs.Paper.Frontier.BankPicked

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

theorem nearby {A : Type} [DecidableEq A] {N : ℕ} (x : Block A N) : apart 4 x x := by
  simp [apart,differences]

theorem oneWord (u : Bool) (x : Plane)
    (h : stripe a j Slot.buffer x =
      (packet a j).code.encode (group a j (impulse j.s u))) :
    Single.saved j.s a.degree x = Single.coded (s:=j.s) a.scale u := by
  refine (Ribbon.asWord (s:=j.s) (l:=Slot.buffer) (t:=0) a.scale x).symm.trans ?_
  have e := congrArg (Recover.single (d:=degree j.s a.degree) (N:=checks j.s+8)) h
  refine e.trans ?_
  have inp : group a j (impulse j.s u) = Single.impulse j.s a.degree u := by
    unfold group impulse Single.impulse Single.lastPin
    rfl
  have p := Recover.encode (header_room j.s a.scale) (group a j (impulse j.s u))
  rw [inp] at p ⊢
  exact p

end
end Gacs.Paper.Frontier.WorkBand.Banks
