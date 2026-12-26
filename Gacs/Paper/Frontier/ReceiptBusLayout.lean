module

public import Gacs.Paper.Uniform.LiveCallerPort
public import Gacs.Paper.Uniform.LiveScalarCompute

/-! §§18.1 and 19.1. Every link coordinate lies in the protected interval of the actual correcting decoder. Legalization and argument preparation, including their majority writes, leave every such old order intact. -/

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

def OnLink (k : ℕ) := 64 ≤ k ∧ k < 80

theorem onLink (q l h : Bool) : OnLink (Slot.box (Slot.link q l false) h) := by
  unfold OnLink
  cases q <;> cases l <;> cases h <;> decide

structure Fixed (k : ℕ) (q : Live.Task) : Prop where
  leg : q.leg = none
  same : ∀ o, (q.assign o).move k = o.move k ∧ (q.assign o).action k = o.action k
  spare : Scalar.spare q k

theorem noop : Fixed k blank := ⟨rfl,fun _ => ⟨rfl,rfl⟩, Scalar.quietZero _ rfl⟩

theorem tallying (o : Orders) {a : ℕ} (place : a < 30) (mark : OnLink k) (x y z : ℕ) :
    (o.majority a x y z).move k = o.move k ∧ (o.majority a x y z).action k = o.action k := by
  have low : k ≠ Slot.box a false := by unfold OnLink at mark; simp [Slot.box];omega
  have high : k ≠ Slot.box a true := by unfold OnLink at mark; simp [Slot.box];omega
  exact ⟨rfl,by simp [Orders.majority,Orders.act,low,high]⟩

theorem off {a : ℕ} (mark : OnLink k) (place : a < 30 ∨ a = drawSlot) :
    Warp.away k a := by
  unfold Warp.away Live.low Live.high Slot.box
  simp only [Bool.toNat_false,Bool.toNat_true]
  have skip : k ≠ Systematic.relay := by unfold OnLink at mark;unfold Systematic.relay Slot.work;omega
  unfold OnLink at mark
  rcases place with q|rfl
  · omega
  change _ ∧ _ ∧ k ≠ 2*55 + 0 ∧ k ≠ 2*55+1
  omega

variable (mark : OnLink k) (inside : Wave.inside v.s v.addr)
    (scale : Height.Scale v.s.plan r)
include mark inside scale

theorem legal {a : ℕ} (small : a < 30) (t : ℕ) : Fixed k (v.legalize a t) := by
  unfold Visit.legalize
  dsimp only
  split
  · exact ⟨rfl,fun o => tallying o small mark _ _ _,Scalar.quietZero _ rfl⟩
  split
  · exact noop
  split
  · exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,Scalar.decoder _ _ _ _ (by
      unfold OnLink at mark;unfold Slot.decoded;omega)⟩
  exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,Scalar.encoder _ _ _ _ _ inside scale (.inl rfl)
    (Or.inl (by unfold Slot.check;omega)) (off mark (Or.inl (by unfold Slot.check;omega)))⟩

theorem prep (a t : ℕ) : Fixed k (v.prepare a t) := by
  unfold Visit.prepare
  dsimp only
  split
  · apply legal mark inside scale
    have h (i : ℕ) : (if i == 2 then Slot.util else Slot.retrieved (i == 1)) < 30 := by
      split;decide
      unfold Slot.retrieved;have := Bool.toNat_le (i==1);omega
    exact h _
  generalize t - (if a == 0 then 6*v.legalPeriod else 0) = u
  have miss (x : Bool) : k ≠ 2*Slot.arg (if x then 2 else 0) := by
    unfold OnLink at mark
    cases x <;> simp [Slot.arg] <;> omega
  split
  · exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,Scalar.decoder _ _ _ _ (by
      unfold OnLink at mark;unfold Slot.arg;omega)⟩
  split
  · exact noop
  split
  · exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,Scalar.decoder _ _ _ _ (miss _)⟩
  have h (b : Bool) : k ≠ Systematic.pin (.adjArgument b) := by
    unfold OnLink at mark
    cases b <;> simp [Systematic.pin,Track.number] <;> omega
  have f (b : Bool) : (Live.Scope.adjacent b).number ≠ 6 := by cases b <;> decide
  exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,Scalar.directPin _ (.adjacent _) _ _ _ (h _) (f _)⟩

end Reserve.Bus

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

