module

public import Gacs.Paper.Frontier.WorkBandJobDates

/-! §19.5. Take the real decoder trace at each pitch’s own crossing and no read from a chosen future output. The job and local preservation through argument loading imply the send contract. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Caller.Field Loading Loading.Recheck
open Live.Parity.Height Live.Recover
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


theorem onTape {cfg : Plan} {reader : Literal cfg 128}
    (a : Assembly.Sized g K reader) (j : Stage a.design δ) {i : Fin (wordLength j.s)} : i.val < j.s.Q := by
  have bound := (Nat.le_self_pow (by decide : 2 ≠ 0) (wordLength j.s)).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 1000000 by decide)).trans (validatorFits a j))
  exact i.isLt.trans_le bound

def throughReset (o : ℤ) (lo hi : Time) (r y : Fin 3) :=
  ∀ i : Fin (wordLength j.s),
    untouched a j o lo hi i.val (jobEnd j.s r y) (resetAge j.s r) (argumentAddr y).val

def atDecoder (o : ℤ) (lo hi : Time) (r y : Fin 3) :=
  fun z i k => if Pulse.own k then bankTrace a j o lo hi (jobBegin j.s r y) z i k else false

theorem pinOwned (y : Fin 3) : Pulse.own (argumentAddr y).val := Or.inl (argumentFit y)

theorem railOwned (y : Fin 3) (b : Bool) : Pulse.own (Slot.box (sourceRail y) b) := by
  fin_cases y <;> cases b <;> left <;> decide

include b in
theorem deliverJobs
    (inputs : ∀ y, tied a j o lo hi y (atDecoder a j o lo hi r y 0))
    (calls : ∀ y, playsReader j.s y (atDecoder a j o lo hi r y) 0)
    (stable : ∀ y, throughReset a j o lo hi r y) : jobsAt a j o lo hi r := by
  intro y
  refine ⟨_,0,inputs y,calls y,?_⟩
  intro i w date early last
  obtain ⟨ready,send,upper⟩ := jobDates a j b.room r y
  rw [zero_add,atDecoder,ite_eq_left (pinOwned y)]
  exact lateAt a j b (onTape a j) ready upper date (send.trans early) last (stable y i)
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
