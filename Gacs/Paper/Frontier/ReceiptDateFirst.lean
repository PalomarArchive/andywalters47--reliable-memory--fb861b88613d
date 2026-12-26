module

public import Gacs.Paper.Frontier.ReceiptDateShelf

/-! §18.1. One actual activation at the leading sender, after a single strict age increase. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen ClearLine
open Live.Mail Live.Mail.Drain
namespace Freshness
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ} {clock : ℤ → Time → ℕ}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper

def clearBy (q : ℤ) (lo h : Time) := shelf q lo h+h

theorem beforeShelf (q : ℤ) (lo h : Time) : lo ≤ shelf q lo h := le_self_add
theorem beforeClear (q : ℤ) (lo h : Time) : lo+h ≤ clearBy q lo h :=
  add_le_add_left (beforeShelf q lo h) h

/-- At a genuine first visit, all later stamps at this position have an
age bounded by the final clock at their own respective origins. -/
structure Visit (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (clock : ℤ → Time → ℕ) (q : ℤ) (lo base : Time) (p : Token) (i : ℤ) (t : Time) : Prop where
  after : clearBy q lo A.M.P.upper < t
  step : switch A.h (axis i) t
  tag : lane A axis takeAt t i = some p
  prior : ∀ r ∈ Set.Ico (shelf q lo A.M.P.upper) t, lane A axis takeAt r i ≠ some p
  dated : Current A axis takeAt clock i t base

structure NewMark (clock : ℤ → Time → ℕ) (q : ℤ) (lo h : Time) (p : Token) : Prop where
  home : p.home = q-1
  new : clock (q-1) (clearBy q lo h) < p.time

variable {base : Time}
    (run : Service A axis takeAt lo hi q)
    (issued : Stamps A axis takeAt lo hi q clock)
variable (flame : Enabled A axis takeAt lo hi q)
    (leaseFee : Charges A axis takeAt lo hi q)
include run issued flame leaseFee

/-- Take a real posting seen after the strict increment, then choose the first
installation of that exact stamp since the older mobile labels were priced. -/
theorem firstPass {d : Time} (size : 2 ≤ q) (last : base ≤ hi)
    (start : clearBy q lo H ≤ d)
    (climb : clock (q-1) (clearBy q lo H) < clock (q-1) d)
    (room : renewedBy q d H ≤ base) :
    ∃ p w, NewMark clock q lo H p ∧ w ≤ renewedBy q d H ∧
      Visit A axis takeAt clock q lo base p (q-1) w := by
  have paid := (beforeClear q lo H).trans start
  obtain ⟨u,t,early,gap,after,done,call,blank,p,hit,label⟩ :=
    firstLine run flame leaseFee size (add_le_add_left (le_self_add.trans paid) H)
      (room.trans last)
  have date := done.trans room
  have lower := lt_of_add_lt_add_right gap
  have newer : clock (q-1) (clearBy q lo H) < p.time := by
    rw [issued.written _ (by omega) (by omega) _ _ early (date.trans last) call blank p hit label]
    exact climb.trans_le (issued.forward _ (by omega) (by omega) _ _
      (le_self_add.trans paid) lower.le (call.before.le.trans (date.trans last)))
  have through := start.trans (lower.trans call.before).le
  have old : ∀ r ∈ Set.Icc (shelf q lo H) (clearBy q lo H), L r (q-1) ≠ some p := by
    intro r span seen
    have bound := throughShelf run issued flame leaseFee size (through.trans (date.trans last))
      span label seen (by omega)
    exact newer.not_ge (by rwa [label] at bound)
  obtain ⟨v,w,_,_,whenAt,birth,previous⟩ := bornAfter run (by omega) label
    (beforeClear q lo H) through (date.trans last) (old _ ⟨le_self_add,le_rfl⟩) hit
  have first := (le_self_add.trans (paidShelf q lo H) : opened q lo H ≤ shelf q lo H)
  have passed := first.trans (le_self_add.trans whenAt.1.le)
  have enough := passed.trans (whenAt.2.trans date)
  refine ⟨p,w,⟨label,newer⟩,whenAt.2.trans done,
    whenAt.1,birth.step,birth.mark,?_,(fromBlank run issued (by omega) flame leaseFee size enough last).after passed⟩
  intro r range
  rcases le_total r (clearBy q lo H) with before|late
  · exact old r ⟨range.1,before⟩
  exact previous r ⟨late,range.2⟩
end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


