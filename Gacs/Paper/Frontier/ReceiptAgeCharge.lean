module

public import Gacs.Paper.Frontier.ReceiptRack
public import Gacs.Paper.Uniform.LiveSeal

/-! VERIFIER #4309. §§18–19. Installed physical register after a guarded call. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot


/-- §18. Exact outward credit on one old member, only for age.
No geometric assumption on an already incoming or stored stamp. -/
def paidAt {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (x : ℤ) (k : Bool) (f : Live.Field) (lo hi : Time) :=
  ∀ {u t}, lo ≤ u → t ≤ hi → PhysicalRead j.A x u t →
    let c := sight a j x u
    needsAge f false c.center.here = true →
      ∀ z, Live.sent j.s .guarded c k false f = some z → ageBound j.s c.center.here z

def creditLine {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (src : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo hi : Time) :=
  ∀ n, n < j.s.Q → paidAt a j (src n) k f lo hi

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {src : ℕ → ℤ} {k : Bool} {f : Live.Field} {lo hi u v : Time}

theorem creditLine.during (p : creditLine a j src k f lo hi) (low : lo ≤ u) (high : v ≤ hi) :
    creditLine a j src k f u v :=
  fun n on _ _ left right => p n on (low.trans left) (right.trans high)

theorem creditLine.choice (p : creditLine a j src k .age lo hi) (d : Live.Field) :
    creditLine a j src k d lo hi := by
  cases d
  all_goals first | exact p | intro n on t w left right act c h; contradiction

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
