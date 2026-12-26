module

public import Gacs.Paper.Frontier.ChargeUpdate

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

open Live.Protection
variable {s : Level} {x y : Memory} {bit : Bool}
variable (move : Update s i d x y)
include move

theorem Update.closeResult (room : 400000000 ≤ s.plan.R) (last : d+1=s.process)
    (bit : Bool) :
    y.narrow (Slot.box Slot.hold bit) = Banks.chosen x.narrow bit ∧
      (∀ k, own k → 10 ≤ k → y.narrow k = x.narrow k) := by
  obtain ⟨z,adv,m,_,_,age,old,rows⟩ := move.rows
  have q := finalCall (z:=z) room m (by rw [age,last]) adv bit
  rw [old] at q
  refine ⟨(rows _ (count (store _ (Or.inl (by decide)) bit))).trans q.1,?_⟩
  intro k ok hi
  exact (rows _ (count ok)).trans (q.2 _ ok hi)

theorem Update.stored (room : 400000000 ≤ s.plan.R) (on : i < s.Q)
    (scale : Scale s.plan n) (c : Option (Fin 3)) (bit : Bool)
    (low : start s c + Pulse.fee s ≤ d) (hi : d < s.process) :
    y.narrow (Slot.box (slot c) bit) = x.narrow (Slot.box (slot c) bit) := by
  have key := store _ (slotBound c) bit
  rcases Nat.eq_or_lt_of_le (show d+1 ≤ s.process from hi) with eq|early
  · exact (move.closeResult room eq bit).2 _ key (by
      have := watching c bit; unfold watched at this;omega)
  obtain ⟨p,job,ok⟩ := calendar c bit on scale low
  have day := (paid s room c).1
  obtain ⟨z,adv,m,_,addr,age,old,rows⟩ := move.rows
  have written := Banks.before (s:=s) (z:=z) (u:=p) adv m (by rw [age];omega)
    (by rw [age];exact early) (by rw [TailRails.station,addr,age];exact job) key ok.2.1
  rw [ok.2.2,old] at written
  exact (rows _ (count key)).trans written

/-- The refresh schedule can inspect the newly latched order.
Its quietness on the protected inputs uses the actual live tag. -/
theorem Update.refresh (live : Crossing.tag false x.votes.order)
    (fee : Crossing.doneAt s < s.growing)
    (early : initial k) (day : s.process ≤ d) (last : d < opened s) :
    y.narrow k = x.narrow k := by
  obtain ⟨z,advance,m,germ,_,age,old,rows⟩ := move.rows
  have kept : z.center.old.votes.order % 4 ≠ 1 := by
    rw [old]
    change 2 ≤ _ % 4 at live
    omega
  have stop : opened s ≤ Crossing.doneAt s := by
    unfold Crossing.doneAt Crossing.commitAt Protection.endAt
    change opened s ≤ opened s + _ + _
    omega
  refine (rows k (count (original _ early))).trans ?_
  refine Eq.trans ?_ (congrArg (fun x : Memory => x.narrow k) old)
  apply reloading s z (cfg s) advance m germ rfl kept (by rw [age];exact day)
    (by rw [age];exact (last.trans_le stop).trans fee) _ early
  rw [age,TailRails.station];exact last
end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
