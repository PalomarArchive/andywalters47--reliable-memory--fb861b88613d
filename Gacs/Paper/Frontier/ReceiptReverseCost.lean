module

public import Gacs.Paper.Frontier.ReceiptReverseOffer

/-! §18.1. Two charged relative increments, one reverse sweep and one forward delivery cost less than 6570 Q upper dwells together. This is a per-field service price, before any latch acceptance condition. -/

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

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

def firstRise (s : Level) (base : Time) := base+2000*(s.Q:Time)*s.high
def issueCut (s : Level) (base : Time) := sameThrough s.Q (firstRise s base) s.high
def secondRise (s : Level) (base : Time) := firstRise s (issueCut s base)
def mailBy (s : Level) (base : Time) := sweepBy s.Q (secondRise s base) s.high
def offerBy (s : Level) (base : Time) := mailBy s base +17*(s.Q:Time)*s.high

theorem offerPrice (s : Level) (base : Time) :
    offerBy s base = base+(6569*(s.Q:Time)+8)*s.high := by
  unfold offerBy mailBy secondRise issueCut firstRise sameThrough sweepBy renewedBy fillTime
  simp only [Int.toNat_natCast]
  ring

theorem cheap (s : Level) (base : Time) :
    offerBy s base ≤ base+6570*(s.Q:Time)*s.high := by
  rw [offerPrice]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ zero_le
  have enough : (8:Time) ≤ (s.Q:Time) := by
    exact_mod_cast (show 8 ≤ s.Q by have := (stages s).1;omega)
  calc
    _ ≤ 6569*(s.Q:Time)+s.Q := add_le_add_right enough _
    _ = _ := by ring

structure Advances (j : Stage a.design δ) (fromRow : ℕ → ℤ) (lo base hi : Time)
    : Prop extends Interval a j fromRow lo hi where
  early : ∀ n, n < j.s.Q →
    ageAt j (fromRow n) base < ageAt j (fromRow n) (firstRise j.s base)
  late : ageAt j (fromRow (j.s.Q-1)) (issueCut j.s base) <
    ageAt j (fromRow (j.s.Q-1)) (secondRise j.s base)
  warmed : ∃ root a₀ b head n, j.BodyStrip root a₀ b head ∧ n < j.s.Q ∧
    fromRow (j.s.Q-1) = Nineteen.place j.s root n ∧
    EarlyStrip.margin j a₀ ≤ lo ∧ hi ≤ b ∧
    ∀ v ∈ Set.Icc lo hi, (stateRow j.r j.h root v n).age.val ≤ Gap15.stopAt j.s

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


