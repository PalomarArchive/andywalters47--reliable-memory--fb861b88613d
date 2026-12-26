module

public import Gacs.Paper.Frontier.ReceiptKeeps

/-! §18.1. A first stamp advances one pitch at a time in a receiving row initially silent for one upper dwell. The final physical call exposes the actual old lane to Get-side. -/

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

structure ReadyRow (loc : ℕ → ℤ) (k : Bool) (f : Live.Field)
    (lo seed hi : Time) : Prop where
  line : File a j loc k lo hi
  window : lo+j.s.high ≤ seed
  quiet : ∀ i, i < j.s.Q → ∀ t ∈ Set.Icc lo seed, landedAt a j loc k f i t = none
  quick : ∀ i, i < j.s.Q → Quick j.A (loc i) lo hi

structure Hop (loc : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo seed : Time)
    (i : ℕ) (z : Live.Stamp) (atT : Time) (src : ℕ) : Prop where
  later : seed < atT
  switched : switch j.h (loc i) atT
  stamp : landedAt a j loc k f i atT = some z
  before : ∀ v ∈ Set.Ico lo atT, landedAt a j loc k f i v = none
  carried : ∃ u, seed ≤ u ∧ PhysicalRead j.A (loc i) u atT ∧
    (Live.incoming j.s (sight a j (loc i) u) k true f).letter = some z ∧
    ((Live.Mail.place j.s k i : ℤ) = (z.target:ℤ) →
    Live.addressed j.s .guarded (sight a j (loc i) u) k f = some (z,some (!k),src))


variable {z : Live.Stamp} {m src : ℕ} (row : ReadyRow a j loc k f lo seed hi)
include row

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
