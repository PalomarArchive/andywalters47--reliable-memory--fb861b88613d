module

public import Gacs.Paper.Uniform.LiveScalarFree

/-! §19.11. No task between the end of commit and Grow changes either scalar rail. Hence the actual upper codeword, checks included, reaches both Hold locations. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

theorem after (w : Visit) {a c : ℕ} (C : Command w.s a c) (b : Bool)
    (e : resumeAt w ≤ n) : waits b (w.after C n) := by
  have front (t : ℕ) : waits b (w.restore C t) := by
    unfold Visit.restore
    split
    · exact holdIdle _
    exact holdSpread _ _ _ _ _ _ _ (by decide)
  have post (t : ℕ) : waits b (w.displays t) := by
    unfold Visit.displays
    split
    · exact holdSpread _ _ _ _ _ _ _ (show Slot.temp _ ≠ Slot.hold from fun h => by
        unfold Slot.temp Slot.hold at h;omega)
    exact holdIdle _
  unfold resumeAt commitAt endPass at e
  rw [Visit.after,ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  split_ifs
  · exact holdIdle _
  · apply front
  apply post

theorem staying (v : Literal p m) (y : Wave.Triple s) (i : ℤ) (b : Bool)
    (e : resume s p ≤ n) : waits b (issuedAt v y i n) := by
  let u := n-done s p
  have bound : resumeAt (visitAt p s i) ≤ u := by
    change resumeAt (bench p s) ≤ _
    unfold u;unfold resume at e;omega
  have f : n = done s p+u := by unfold u;unfold resume at e;omega
  rw [f,ReadBack.actual]
  exact after _ _ _ bound

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
variable (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include cap ok codec

theorem grown (g : Symbols s.next) (k : Bits s.next r) :
    let a := index s.next g.val k.val
    registers v d x (date s.next a s.next.growing) a
      (Slot.box Slot.hold (rail s.next g)) = response v d x y ok g k := by
  intro a
  let b := rail s.next g
  have e := ballotDate reads.cost
  have small : a < s.next.Q := inside (s:=s.next) ok g k
  have addr : Wave.inside s.next a := ⟨by omega,by omega⟩
  suffices ∀ t, date s.next a (resume s p) ≤ t → t ≤ date s.next a s.next.growing →
      registers v d x t a (Slot.box Slot.hold b) = response v d x y ok g k by
    exact this _ (by unfold date;omega) le_rfl
  intro t start end₀
  induction t,start using Nat.le_induction with
  | base => exact chosen h reads md setup cap ok codec g k
  | succ t lo ih =>
    have beginAt : entry s.next a ≤ t := by rw [entry_date];unfold date at *;omega
    have ctl : waits b (issuedAt v y a (Wave.count s.next a t)) := by
      apply staying
      unfold Wave.count;unfold date at lo;omega
    have after' : Protection.endAt (visitAt p s a) ≤ Wave.count s.next a t := by
      change ballots s p ≤ _
      have r₀ := resumed (s:=s) (p:=p)
      unfold Wave.count;unfold date at lo;omega
    exact (addressing h reads md addr beginAt end₀ after' b ctl).trans (ih (by omega))


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

