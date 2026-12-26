module

public import Gacs.Paper.Frontier.ReceiptBusLayout

/-! §18.1. Neither the pending sender jobs nor the local vote can interfere with a raw data link throughout Compute, including the active parity and random passes. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Live.Parity Live.Parity.Pulse Live.Parity.Pulse.BusRun
open Live.Desk
namespace Reserve.Bus
variable {v : Visit} {s : Level} {k r : ℕ}

theorem flags (mark : OnLink k) (t : ℕ) : Fixed k (v.flags t) := by
  unfold Visit.flags
  dsimp only
  have f (b : Bool) : (Live.Scope.adjacent b).number ≠ 6 := by cases b <;> decide
  have far (b : ℕ) (h : 22 ≤ b ∧ b ≤ 26) : k ≠ Live.Systematic.pin (Live.whole b) := by
    change k ≠ 2*b
    unfold OnLink at mark;omega
  split
  · exact noop
  split
  · exact noop
  split
  · exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,Scalar.directPin _ (.adjacent _) _ _ _ (far (Slot.flag _) (by
      unfold Slot.flag;have := Bool.toNat_le (decide (4 ≤ t/(v.gap+v.code)));omega)) (f _)⟩
  exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,Scalar.directPin _ (.adjacent _) _ _ _ (far (Slot.flagCheck _) (by
    unfold Slot.flagCheck;omega)) (f _)⟩

theorem beforeProcess (mark : OnLink k) (inside : Wave.inside v.s v.addr)
    (scale : Height.Scale v.s.plan r) (c : Live.Clock) : Fixed k (v.compute c) := by
  unfold Visit.compute
  split
  · exact noop
  rename_i active
  have small : c.round < 3 := by
    by_contra! bad;exact active (by simp [bad])
  split
  · split
    · exact flags mark _
    exact noop
  split
  · exact prep mark inside scale _ _
  split
  · have eq : Slot.vote c.round < 30 := by unfold Slot.vote;omega
    exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,Scalar.encoder _ _ _ _ _ inside scale
      (.inr (.inl rfl)) (.inl eq) (off mark (.inl eq))⟩
  split
  · exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,Scalar.encoder _ _ _ _ _ inside scale
      (.inr (.inr rfl)) (.inr rfl) (off mark (.inr rfl))⟩
  exact noop

theorem held (s : Level) (n : ℕ) (o : Orders) (link : OnLink k) :
    (Live.hold s n o).move k = o.move k ∧ (Live.hold s n o).action k = o.action k := by
  rw [Live.hold]
  split
  · exact tallying o (by decide) link _ _ _
  exact ⟨rfl,rfl⟩

variable {q : Live.Task}

theorem emptyJob (mark : OnLink k) (slot : Fixed k q) (clean : ∀ u, q.pending = some u → u.scope.number ≠ 7) :
    clearAt (Live.Caller.Last.draw q) k := by
  unfold Live.Caller.Last.draw
  cases h : q.pending with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some u =>
    exact Recover.Receiver.protectedAt (clean u h) (Or.inl mark.2)
      (show 0 < k from lt_of_lt_of_le (by decide) mark.1) (slot.spare _ h)

theorem unchanged (mark : OnLink k) (slot : Fixed k q) (clean : ∀ u, q.pending = some u → u.scope.number ≠ 7) (i : Ten.Input View)
    (o : Orders) (march : Bool) (age : ℕ) :
    weave i (Live.visible
      (narrowRow (Live.hold s age (carrying s i q.leg (q.assign o) march).2)
        ((q.pending.map Recover.Receiver.program).getD {}) q.pending)
      (fun b => (i.side b).head.live)) k =
    Live.Caller.copyLane i o k := by
  let src := Live.hold s age (q.assign o)
  rw [slot.leg,carrying_none]
  have sel : narrowRow src ((q.pending.map Recover.Receiver.program).getD {}) q.pending =
      Live.merge (mirror src) (Live.Caller.Last.draw q) := by
    unfold narrowRow Live.Caller.Last.draw
    cases q.pending <;> rfl
  rw [sel]
  have same : src.move k = o.move k ∧ src.action k = o.action k := by
    have h := held s age (q.assign o) mark
    exact ⟨h.1.trans (slot.same _).1,h.2.trans (slot.same _).2⟩
  have job := emptyJob mark slot clean
  simp [Live.Caller.copyLane,weave,Live.visible,Live.merge,mirror,job.2.1,job.2.2,same.1,same.2]
  rfl

end Reserve.Bus

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

