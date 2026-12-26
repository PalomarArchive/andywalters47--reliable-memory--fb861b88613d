module

public import Gacs.Paper.Frontier.ReceiptMarked
public import Gacs.Paper.Frontier.ReceiptOpening

/-! §18.1. A physical sending strip in travel order, allowing different ages and either orientation. The outer port on the trailing end is tested for absence of incoming sending-lane traffic, separately from other traffic at that site. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail
variable {loc : ℕ → ℤ} {i n : ℕ} {seed : Time}

structure File (loc : ℕ → ℤ) (k : Bool) (lo hi : Time) : Prop where
  members : ∀ i, i < j.s.Q → Column a j (loc i) lo hi (Live.Mail.place j.s k i)
  next : ∀ i, i+1 < j.s.Q → Gap15.near j.A (loc i) k = loc (i+1)

def sentAt (loc : ℕ → ℤ) (k : Bool) (f : Live.Field) (i : ℕ) (t : Time) :=
  box a j (j.h (loc i) t) k false f

def emptyBack (loc : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo hi : Time) :=
  ∀ u ∈ Set.Icc lo hi, (Live.incoming j.s (sight a j (loc 0) u) k false f).letter = none

variable (line : File a j loc k lo hi)
include line

theorem previousSite (on : i+1 < j.s.Q) :
    Gap15.near j.A (loc (i+1)) (!k) = loc i := by
  rw [←line.next _ on]
  cases k <;> simp [Gap15.near,Ten.shift]

theorem beforeEdge (on : i+1 < j.s.Q) (head : lo ≤ u) (tail : t ≤ hi)
    (read : PhysicalRead j.A (loc (i+1)) u t) :
    (Live.incoming j.s (sight a j (loc (i+1)) u) k false f).letter = sentAt a j loc k f i u := by
  have seen := sights a j (line.members _ on) (line.members i (by omega))
    (previousSite a j line on) head tail read
  have edge : facing j.s (sight a j (loc (i+1)) u) (!k) = .same := by
    unfold facing Live.edge
    rw [seen.live,seen.neighbor,seen.sender,seen.there]
    have l : Live.Mail.place j.s k ((i:ℤ)+1)+dir (!k) = Live.Mail.place j.s k i := by
      rw [Live.Mail.sweep]
      cases k <;> simp [dir]
    simp [l]
  unfold Live.incoming
  dsimp only
  rw [←facing,edge,seen.rackEq]
  change Option.map (stamped Edge.same) (sentAt a j loc k f i u) = _
  cases sentAt a j loc k f i u <;> rfl

theorem afterEdge (on : i+1 < j.s.Q) (head : lo ≤ u) (tail : t ≤ hi)
    (read : PhysicalRead j.A (loc i) u t) :
    Live.forward j.s (sight a j (loc i) u) k false f = sentAt a j loc k f (i+1) u := by
  have seen := sights a j (line.members i (by omega)) (line.members _ on)
    (line.next _ on) head tail read
  have p : Live.Mail.place j.s k i =
      Live.Mail.place j.s k ((i+1:ℕ):ℤ)-dir k := by
    rw [Int.natCast_add,Int.natCast_one,Live.Mail.sweep,add_sub_cancel_right]
  rw [p] at seen
  exact readAhead f seen

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

