module

public import Gacs.Paper.Frontier.ReceiptDateLanes

/-! §§16.4 and 18.1. The existing donor service and an explicit 7090QH pay the clock and translation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Loading Loading.Post Caller.Field ClearLine Reserve Reserve.Mouth

namespace Freshness
set_option maxRecDepth 3000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)
  {o : ℤ} {k : Bool} {f : Live.Field} {lo hi beginAt anchor cut start finish : Time}
  {n head pivot : ℕ} {ink : Ribbon.Ink}
  (b : Stretch j o lo hi pivot)
  (path : Passage a j o lo k n start finish head beginAt anchor cut ink)
  (last : cut ≤ hi)
local notation "Src" => ClearLine.indices a j (Post.body j o (!k)) k
local notation "Dst" => ClearLine.indices a j o k
local notation "Stop" => settledBy j.s beginAt

def hand (s : Level) (w : Time) := clearBy s.Q w s.high
def edgeTime (s : Level) (w : Time) := firstRise s (hand s w)
def rolled (s : Level) (w : Time) :=
  renewedBy s.Q (edgeTime s w) s.high + (s.Q:Time)*(2*s.high)

theorem paid (s : Level) (w : Time) : rolled s w ≤ settledBy s w := by
  have fee : (3:Time) ≤ 13*(s.Q:Time) := by
    have step : (3:Time) ≤ (s.Q:Time) :=
      by exact_mod_cast (show 3 ≤ s.Q by have := (stages s).1;omega)
    exact step.trans (by simpa using
      (mul_le_mul_of_nonneg_right (by norm_num : (1:Time) ≤ 13) (zero_le : 0 ≤ (s.Q:Time))))
  have bill : rolled s w = w+7077*(s.Q:Time)*s.high+3*s.high := by
    unfold rolled renewedBy edgeTime firstRise hand clearBy shelf
    rw [Int.toNat_natCast]
    ring
  rw [bill]
  calc
    _ ≤ w+7077*(s.Q:Time)*s.high+13*(s.Q:Time)*s.high := by gcongr
    _ = settledBy s w := by unfold settledBy; ring

theorem ordered (s : Level) (w : Time) :
    w ≤ hand s w ∧ hand s w ≤ edgeTime s w ∧ edgeTime s w ≤ rolled s w :=
  ⟨le_self_add.trans le_self_add,le_self_add,
    le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))⟩

include path

/-- This early window ends before Process. The real donor's elapsed age
supplies both monotonicity and the single strict increase used by the pass. -/
theorem earlyBand : ClearLine.Interval a j Src beginAt cut := by
  constructor
  · intro m on t span
    have u := path.path.body.monotone (pitchIndex a j on k) (path.warm.trans span.1)
      span.2 path.path.last
    exact (u.trans (path.path.young _ on)).trans_lt (stages j.s).2.2.2.1
  intro m on t u early later endAt
  exact path.path.body.monotone (pitchIndex a j on k) (path.warm.trans early)
    later (endAt.trans path.path.last)

theorem leaderRises :
    timer a j Src ((j.s.Q:ℤ)-1) (hand j.s beginAt) <
    timer a j Src ((j.s.Q:ℤ)-1) (edgeTime j.s beginAt) := by
  obtain ⟨left,_,right⟩ := ordered j.s beginAt
  have enough := right.trans ((paid j.s beginAt).trans
    ((le_self_add.trans path.entered).trans path.till))
  have size := (stages j.s).1
  unfold timer
  rw [show ((j.s.Q:ℤ)-1).toNat = j.s.Q-1 by omega]
  exact rises a j path.path.body path.warm path.path.last (by omega)
    left enough (path.path.young _ (by omega))
end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


