module

public import Gacs.Paper.Frontier.ReceiptWaveSweep

/-! §18.1. Interior hops in the receiving colony on the physical history, including the reflected address order. -/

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

def landedAt (loc : ℕ → ℤ) (k : Bool) (f : Live.Field) (i : ℕ) (t : Time) :=
  box a j (j.h (loc i) t) k true f

variable (line : File a j loc k lo hi) (on : i+1 < j.s.Q)
    (low : lo ≤ u) (high : t ≤ hi)
include line on low high

theorem incomingInside (read : PhysicalRead j.A (loc (i+1)) u t) :
    (Live.incoming j.s (sight a j (loc (i+1)) u) k true f).letter =
      landedAt a j loc k f i u := by
  have seen := sights a j (line.members _ on) (line.members i (by omega))
    (previousSite a j line on) low high read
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
  change Option.map (stamped Edge.same) (landedAt a j loc k f i u) = _
  cases landedAt a j loc k f i u <;> rfl

theorem forwardInside (read : PhysicalRead j.A (loc i) u t) :
    Live.forward j.s (sight a j (loc i) u) k true f =
      landedAt a j loc k f (i+1) u := by
  have seen := sights a j (line.members i (by omega)) (line.members _ on)
    (line.next _ on) low high read
  have p : Live.Mail.place j.s k i =
      Live.Mail.place j.s k ((i+1:ℕ):ℤ)-dir k := by
    rw [Int.natCast_add,Int.natCast_one,Live.Mail.sweep,add_sub_cancel_right]
  rw [p] at seen
  unfold Live.forward
  rw [←facing,along seen,seen.rackEq];rfl

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
