module

public import Native22.History
public import Native22.Passage
public import Gacs.Paper.Frontier.WorkBandAllJobs
public import Gacs.Paper.Frontier.WorkBandEndCover
public import Gacs.Paper.Frontier.WorkBandReentry
public import Gacs.Paper.Frontier.GuardPrintErased
public import Gacs.Paper.Frontier.WorkBandActive

/-! A paid old vacancy forces retirement in every column. The linked
second capture rules out this retirement. -/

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

theorem LastStamp.no_scrub (last : LastStamp j o u w)
    (current : captures j.r j.h o w) (link : linkedDates j.r j.h o u w)
    (vacant : RawPrint j o u = j.U.L.vacancy.vac)
    (clear : j.clearBand o a w) (early : a+3*j.s.high ≤ u) :
    False := by
  let A := Ribbon.receiver305 g
  have room := Assembly.receiver.room g
  have fund : Gap15.funded j.s := Gap15.affordable (le_trans (by decide) room)
  obtain ⟨lo,hi,prior,uh,_,_,_,b,continues⟩ :=
    Stage.linkedPassage last.stamp current last.strict link clear early room fund
  let x := atMachine A j o lo hi
  have data : WorkBand.Two j o lo hi x := actualFeeds A j b
  have empty : x.center.2.1.kind = .vac := (machineKind A j b ⟨prior,uh.le⟩ last.stamp).trans
    (congrArg (fun z : j.U.S => z.2.1.kind) vacant)
  exact (WorkBand.kept_pair A j b data continues).1 empty

theorem LastStamp.read_scrub (last : LastStamp j o u w)
    (current : captures j.r j.h o w) (link : linkedDates j.r j.h o u w)
    (vacant : RawPrint j o u = j.U.L.vacancy.vac)
    (clear : j.clearBand o a w) (early : a+3*j.s.high ≤ u) :
    RawPrint j o w = (false,Control.Natal.print j.s.next false,fun _ => false) := by
  exact (last.no_scrub current link vacant clear early).elim

end
end Gacs.Paper.Frontier.Cradle.Glass
