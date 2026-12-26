module

public import Gacs.Paper.Frontier.BankAct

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

open Systematic Systematic.Proc
variable (bit : Bool)
def bare (q : Live.Task) :=
  avoids q.leg (Slot.box Slot.hold bit) ∧
  (∀ o, Proc.action (q.assign o) (Slot.box Slot.hold bit) = Proc.action o (Slot.box Slot.hold bit)) ∧
  order q.pending = {}

theorem emptyTask : bare bit Live.blank := ⟨fun _ e => (by cases e),fun _ => rfl,rfl⟩

theorem movement {l : Option Leg} (safe : avoids l (Slot.box Slot.hold bit)) :
    bare bit (Live.copy l) := ⟨safe,fun _ => rfl,rfl⟩

theorem slideAt (s : Level) (a c x y u t : ℕ) (e : c ≠ Slot.hold) :
    bare bit (Live.copy (transferPair s a c x y u t)) :=
  movement bit (TailRails.guarded bit _ _ _ (TailRails.off bit e _))

theorem mirrorAt (s : Level) (a c x t : ℕ) (d : Bool) (e : c ≠ Slot.hold) :
    bare bit (Live.copy (spread s a c x t d)) :=
  movement bit (TailRails.spreadSafe bit _ _ _ _ _ _ e)

theorem tallied (a c : ℕ) (e : a ≠ Slot.hold) : bare bit (Live.tally a c) := by
  refine ⟨fun _ h => (by cases h),fun o => ?_,rfl⟩
  have ne (d : Bool) : Slot.box Slot.hold bit ≠ Slot.box a d := by
    intro h;exact TailRails.off bit e d (congrArg Place.bank h.symm)
  simp only [Live.tally,Live.assign,Proc.action,Orders.majority,Orders.act,ite_eq_right (ne _)]

theorem sliceFree (w : Visit) (b : Bool) (t r : ℕ) : bare bit (w.slice b r t) := by
  unfold Visit.slice
  dsimp only
  split_ifs <;> exact emptyTask bit

theorem spareOne (w : Visit) (b : Bool) (i t : ℕ) : bare bit (w.onePacket b i t) := by
  have next (age : ℕ) : bare bit (w.nextSlice i age) := by
    rw [Visit.nextSlice]
    split
    · exact mirrorAt _ _ _ _ _ _ _ (by decide)
    split
    · exact slideAt _ _ _ _ _ _ _ _ (by decide)
    exact emptyTask _
  have slide (age : ℕ) : bare bit (w.slide i age) := by
    rw [Visit.slide]
    split
    · exact emptyTask _
    dsimp only
    exact slideAt bit w.s _ (Slot.toUpdate (age/(40*w.s.Q))) _ _ _ _
      (Nat.ne_of_gt ((show 4<22 by decide).trans_le (Nat.le_add_right 22 _)))
  have target : (if b then Slot.updated else Slot.refresh) ≠ Slot.hold := by cases b <;> decide
  simp only [Visit.onePacket]
  split
  · split
    · exact next _
    exact mirrorAt _ _ _ _ _ _ _ (by decide)
  split
  · exact sliceFree _ _ _ _ _
  split
  · exact tallied _ _ _ target
  split
  · exact mirrorAt _ _ _ _ _ _ _ target
  split
  · exact slide _
  exact emptyTask _

theorem refresh (w : Visit) (b : Bool) (t : ℕ) : bare bit (w.repair b t) := by
  simp only [Visit.repair]
  split
  · split
    · rw [Visit.putFirst]
      split
      · exact slideAt _ _ _ _ _ _ _ _ (by decide)
      exact mirrorAt _ _ _ _ _ _ _ (by decide)
    exact emptyTask _
  split
  · exact emptyTask _
  exact spareOne _ _ _ _ _

end
end Gacs.Paper.Frontier.WorkBand.Banks
