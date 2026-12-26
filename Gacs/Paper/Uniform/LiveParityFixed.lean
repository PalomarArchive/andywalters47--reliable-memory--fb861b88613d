module

public import Gacs.Paper.Uniform.LiveParityClip

/-! §19.1. Project completed rechecks to actual narrow information and terminal reads, for every covered address of the clean tiled line. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

open Pulse Pulse.BusRun Systematic.Repair
variable {p : Plan} {m : ℕ} {V : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z r : ℕ} {y : Wave.Triple s}

def used (s : Level) (i : ℕ) := i ≤ Desk.stem Access.fixed s.next
def wire (V : Literal p m) (D : Seed s) (x : ℤ) (i t : ℕ) :=
  clip (used s i) (Systematic.line V D x i t)

theorem wire_at (t : ℕ) (h : Systematic.watch k) :
    wire V D x i t k = if see (used s i) k then registers V D x t i k else false := by
  rw [wire,clip,Systematic.line,lines,feed,ite_eq_left h.stored]
  rfl

theorem keepAway {b : ℕ} {g : Prop} (e : b < 3) (w : Systematic.watch k)
    (l : see g k) (z : k ≠ 38+2*b) : away k (Slot.check b) := by
  unfold Systematic.watch at w
  unfold see at l
  simp only [away,Systematic.relay,Slot.work,Live.low,Live.high,Slot.check,Slot.box,
    Bool.toNat_false,Bool.toNat_true]
  omega

variable (md : p.mode = .guarded) (setup : p.setup = 305) (codec : p.codec = Syntax.program)
    (c : Funded V (task y)) (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (root : Turn.seat s.next x = 0) (boundAt : i < s.next.Q)
include md setup codec c cap ok root boundAt

theorem rechecked : checked (visitAt p s i) (wire V D x i) := by
  intro h k wk
  have req := opening (V:=V) (D:=D) md c.ready setup root h
  have d : Slot.check h.2.val < 30 := by unfold Slot.check;omega
  have ell : last (visitAt p s i) h = turns p s h + Pulse.fee s.next := by
    unfold last turns first
    congr 1
    unfold visitAt;rw [setup];rfl
  have lo : day (visitAt p s i) (first (visitAt p s i) h) =
      date s.next i (turns p s h) := rfl
  have hi : day (visitAt p s i) (last (visitAt p s i) h) =
      date s.next i (turns p s h+Pulse.fee s.next) := by rw [ell];rfl
  rw [hi,lo,Systematic.transfer]
  by_cases eq : k = 38+2*h.2.val
  · rw [ite_eq_left eq,wire_at _ wk.1,wire_at _ (show Systematic.watch 36 by unfold Systematic.watch;omega)]
    have a := checkLow c cap ok codec (show Slot.decoded < 30 by decide) d req boundAt .narrow
    rw [eq]
    have e : see (used s i) (38+2*h.2.val) ↔ used s i := by
      simp [see,show ¬128 ≤ 38+2*h.2.val by omega]
    have n : see (used s i) 36 ↔ used s i := by simp [see]
    simp only [e,n]
    split
    next m =>
      simp only [inputBit,ite_eq_left (show i ≤ _ from m)] at a
      rw [show 38+2*h.2.val = Live.low (Slot.check h.2.val) by
        simp [Live.low,Slot.box,Slot.check];omega]
      exact a
    rfl
  rw [ite_eq_right eq,wire_at _ wk.1,wire_at _ wk.1]
  split
  next u =>
    exact checkKept c cap ok codec d req boundAt .narrow wk.1
      (keepAway h.2.isLt wk.1 u eq) (by intros;contradiction)
  rfl


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

