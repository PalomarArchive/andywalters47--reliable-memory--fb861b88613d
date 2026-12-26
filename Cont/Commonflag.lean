module

public import Gacs.Paper.Frontier.Proper
public import Cont.Wordflag
public import Cont.Notsoon

/-! **One flagged cell of a stretch shows the flags of all its cells.** From Process on every cell of a stretch carries the marks of the same
next word (`Decision.afterProcess`). So a sender is known from one end cell, without its capture. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot
open Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section

variable {g : Goal} (j : Stage (Assembly.receiver.design g) g.val) {o : ℤ} {lo hi : Time} {pivot : ℕ}

theorem common_flags (b : Stretch j o lo hi pivot) {k : Bool} {t₀ : Time} (time₀ : t₀ ∈ Set.Icc lo hi) {i₀ : ℕ} (on₀ : i₀ < j.s.Q)
    (high₀ : j.s.process < Ballot.ageAt j (Nineteen.place j.s o i₀) t₀)
    (grow : (j.cell (j.h (Nineteen.place j.s o i₀) t₀)).2.core.val.growing k = true) :
    ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing k = true := by
  let a := Ribbon.receiver305 g
  let arg := atMachine a j o lo hi
  have good : j.proper arg := machineClean a j (o:=o) (lo:=lo) (hi:=hi)
  have data := actualFeeds a j b
  intro t time i on high
  have m₀ := Decision.afterProcess a j b data good time₀ i₀ on₀ high₀
  have m := Decision.afterProcess a j b data good time i on high
  exact (congrFun m.2.1 k).trans ((congrFun m₀.2.1 k).symm.trans grow)

end
end Gacs.Paper.SteadyBirth
