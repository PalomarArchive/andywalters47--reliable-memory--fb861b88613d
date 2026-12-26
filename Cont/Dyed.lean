module

public import Gacs.Paper.Frontier.Proper
public import Cont.Blank
public import Gacs.Paper.Frontier.WorkBandDirection

/-! **The logical colour of a row in its growth ages.** From Process on every cell of a stretch carries the colour of the next word
(`Decision.afterProcess`), so the end cell which sends an arm shows one logical colour all the time. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot
open Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section

/-- In its growth ages the row at o shows one logical colour. -/
def dyed {p : Design} {d : ℝ} (j : Stage p d) (o : ℤ) (lo hi : Time) : Prop :=
  ∃ w : Bool, ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, Gap15.growAt j.s < Ballot.ageAt j (Nineteen.place j.s o i) t →
    (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.dominant = w

theorem dyed_of {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {o : ℤ} {lo hi : Time} {pivot : ℕ}
    (b : Stretch j o lo hi pivot) : dyed j o lo hi := by
  let a := Ribbon.receiver305 g
  have good : j.proper (atMachine a j o lo hi) := machineClean a j (o:=o) (lo:=lo) (hi:=hi)
  have fund := (Gap15.affordable b.room).fit
  refine ⟨_,fun t time i on high => (Decision.afterProcess a j b (actualFeeds a j b) good time i on ?_).2.2⟩
  exact (le_self_add.trans fund.1).trans_lt high

end
end Gacs.Paper.SteadyBirth
