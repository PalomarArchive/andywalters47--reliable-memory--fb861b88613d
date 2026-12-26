module

public import Gacs.Paper.Frontier.Proper
public import Dry21.Pin
public import Dry21.Passage
public import Gacs.Paper.Frontier.WorkBandAllJobs
public import Gacs.Paper.Frontier.WorkBandEndCover
public import Gacs.Paper.Frontier.WorkBandReentry
public import Gacs.Paper.Frontier.GuardPrintErased
public import Gacs.Paper.Frontier.WorkBandActive

/-! §20.2. On the installed program the second consecutive strict
capture is occupied. A continuing vote certifies both the old
input and the new output before re-entry. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Ballot WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o : ℤ} {a v u w : Time}

theorem dry_occupied (pair : j.DryPair o a v u w) : j.U.L.present (fromRow j.r j.h o w) := by
  let A := Ribbon.receiver305 g
  have room := Assembly.receiver.room g
  have fund : Gap15.funded j.s := Gap15.affordable (le_trans (by decide) room)
  obtain ⟨lo,hi,uh,hw,dry,paid,b,continues⟩ := pair.passage room fund
  let x := atMachine A j o lo hi
  have data : WorkBand.Two j o lo hi x := actualFeeds A j b
  have clean : j.proper x := machineClean A j
  obtain ⟨old,kept⟩ := WorkBand.kept_pair A j b data continues
  have up : j.undoomed o hi := fun _ on =>
    (WorkBand.retire A j b data on).trans (decide_eq_false (not_or.mpr ⟨old,kept⟩))
  have alive : (j.U.Tr x).1.kind ≠ .vac := by
    rw [Finish.issuedExact A j clean] at kept
    exact kept
  have bound : w ≤ splitEnd j.s hi := by
    by_contra! slow
    have band : j.clearBand o lo (splitEnd j.s hi) :=
      fun y h t l r => dry y h t l (r.trans (add_le_add_left slow.le _))
    obtain ⟨c,next,stop,cap⟩ := postCut b room paid band up
    exact pair.between c (uh.trans next) (stop.trans_lt slow) cap
  have clip : Caller.Clip j o lo hi w (j.s.Q/2) :=
    ⟨room,b.strip,paid,b.late,up,hw.le,.inl bound,j.outer_rim dry,untilEnd b dry⟩
  have final := (Finish.native A j b data clean old alive clip pair.second).2
  exact (congrArg j.U.L.present final).mpr alive

end
end Gacs.Paper.Frontier.Cradle.Glass
