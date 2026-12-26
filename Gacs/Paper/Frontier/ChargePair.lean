module

public import Gacs.Paper.Frontier.ChargePass

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable {d e n z l : ℕ} {u w : Time}
open Parity.Height Cycle.Deposit


open RoundCast Crossing
variable {s : Level} {x y : Memory} {bit value : Bool} {m : Fin 3}

def stated (s : Level) (r : Fin 3) (bit value : Bool) (d : ℕ) (x : Memory) :=
  openAt s r + Pulse.fee s ≤ d ∧ tag false (bank r x.votes) ∧
  x.narrow (Slot.box (Slot.vote r.val) bit) = value

/-- Two data bits until their last read (including a repeated last
read), then their majority in Hold. The tag must outlast both. -/
structure Pair (s : Level) (m : Fin 3) (bit value : Bool) (d : ℕ) (x : Memory) : Prop where
  prior : ∀ r, r ≠ m → openAt s r + Pulse.fee s ≤ d
  tags : ∀ r, r ≠ m → tag false (bank r x.votes)
  data : d < s.process → ∀ r : Fin 3, r ≠ m →
    x.narrow (Slot.box (Slot.vote r.val) bit) = value
  live : s.process ≤ d → tag false x.votes.order
  held : s.process ≤ d → d ≤ tallyAt s → x.narrow (Slot.box Slot.hold bit) = value

theorem Pair.picked (p : Pair s m bit value d x) : tag false (choose x.votes) := by
  apply voteTwo
  fin_cases m
  · exact .inr (.inr ⟨p.tags 1 (by decide),p.tags 2 (by decide)⟩)
  · exact .inr (.inl ⟨p.tags 0 (by decide),p.tags 2 (by decide)⟩)
  · exact .inl ⟨p.tags 0 (by decide),p.tags 1 (by decide)⟩

theorem Pair.voted (p : Pair s m bit value d x) (day : d < s.process) :
    Banks.chosen x.narrow bit = value := by
  apply Banks.majority
  · by_cases h : m = 0
    · exact .inr (p.data day 1 (by omega))
    exact .inl (p.data day 0 (Ne.symm h))
  · by_cases h : m = 1
    · exact .inr (p.data day 2 (by omega))
    exact .inl (p.data day 1 (Ne.symm h))
  · by_cases h : m = 2
    · exact .inr (p.data day 0 (by omega))
    exact .inl (p.data day 2 (Ne.symm h))

theorem waveDone (r : Fin 3) (low : openAt s r + Pulse.fee s ≤ d) :
    Ballots.beginAge s r + 14*s.Q ≤ d+2 := by
  have : 14*s.Q ≤ Pulse.fee s := by simp only [Pulse.fee,Visit.code];omega
  change openAt s r + 14*s.Q ≤ d+2
  omega

theorem arrived (r : Fin 3) (room : 400000000 ≤ s.plan.R) :
    openAt s r + Pulse.fee s + 1 < s.process := by
  have h : openAt s r + Pulse.fee s + 2*s.Q ≤ s.process := (paid s room (some r)).2
  have := (stages s).1
  omega

theorem keptOne (on : i < s.Q) (room : 400000000 ≤ s.plan.R) (scale : Scale s.plan n)
    (inc : d ≤ e) (high : e+1 < s.process)
    (move : Update s i d x y) (old : stated s r bit value d x) : stated s r bit value e y := by
  refine ⟨old.1.trans inc,?_,(move.stored room on scale (some r) bit old.1 (by omega)).trans old.2.2⟩
  rw [tagEq (move.off r (waveDone r old.1)),ite_eq_right (by omega)]
  exact old.2.1

theorem Pair.next (on : i < s.Q) (room : 400000000 ≤ s.plan.R)
    (scale : Scale s.plan n) (fee : Crossing.doneAt s < s.growing)
    (inc : d ≤ e) (up : e ≤ d+1) (move : Update s i d x y)
    (p : Pair s m bit value d x) : Pair s m bit value e y := by
  refine ⟨fun r ne => (p.prior r ne).trans inc,?_,?_,?_,?_⟩
  · intro r ne
    rw [tagEq (move.off r (waveDone r (p.prior r ne)))]
    split
    · exact p.picked
    exact p.tags r ne
  · intro early r ne
    exact (move.stored room on scale (some r) bit (p.prior r ne) (by omega)).trans
      (p.data (by omega) r ne)
  · intro late
    have lead := arrived 2 (s:=s) room
    change tag false (bank 2 y.votes)
    rw [tagEq (move.off 2 (waveDone 2 (by omega)))]
    split
    · exact p.picked
    exact p.live (by omega)
  intro late last
  rcases lt_or_ge d s.process with early|older
  · exact (move.closeResult room (by omega) bit).1.trans (p.voted early)
  exact (move.preserved on scale (p.live older) fee ⟨bit,.inl rfl⟩ older (inc.trans last)).trans
    (p.held older (inc.trans last))

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
