module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandActive
public import Cover21.High
public import Renewal21.Result

/-! §20.3. Without a later conversion, postCut gives a strict earlier
capture. The vote forces both the input and the written word to be occupied.
This is the first alternative of Renewed. -/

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

variable {g : Goal} {j : MachineStage g} {o : ℤ} {d v w : Time}

theorem EarlyWindow.renew (window : EarlyWindow j o d w v)
    (low : settled j.r j.h o v)
    (ban : ∀ c ∈ Set.Ioc w v, ¬j.physicalConversion o c) :
    Renewed j o v := by
  let A := Ribbon.receiver305 g
  have room := Assembly.receiver.room g
  obtain ⟨hi,wh,stop,dry,paid,b,continues⟩ := window.high low ban
  let x := atMachine A j o w hi
  have data : WorkBand.Two j o w hi x := actualFeeds A j b
  have clean : j.proper x := machineClean A j
  obtain ⟨old,kept⟩ := WorkBand.kept_pair A j b data continues
  have up : j.undoomed o hi := fun _ on =>
    (WorkBand.retire A j b data on).trans (decide_eq_false (not_or.mpr ⟨old,kept⟩))
  have alive : (j.U.Tr x).1.kind ≠ .vac := by
    rw [Finish.issuedExact A j clean] at kept
    exact kept
  have band : j.clearBand o w (splitEnd j.s hi) :=
    fun y h t l r => dry y h t l (r.trans (add_le_add_left stop.le _))
  obtain ⟨u,next,bound,stamp⟩ := postCut b room paid band up
  have wu := wh.trans next
  refine ⟨d,u,window.dry,?_,bound.trans_lt stop,stamp,
    (fun c h => ban c ⟨wu.trans h.1,h.2⟩),.inl ?_⟩
  · exact (add_le_add_left le_self_add _).trans (window.paid.trans wu.le)
  have clear : j.clearBand o w u :=
    fun y h t l r => band y h t l (r.trans (add_le_add_left bound _))
  have clip : Caller.Clip j o w hi u (j.s.Q/2) :=
    ⟨room,b.strip,paid,b.late,up,next.le,.inl bound,j.outer_rim clear,untilEnd b clear⟩
  have final := (Finish.native A j b data clean old alive clip stamp).2
  exact (congrArg j.U.L.present final).mpr alive

theorem EarlyWindow.conversion (init : j.startBirth) (seen : MailTime.seen g j)
    (e : j.New) (window : EarlyWindow j e.x d w e.v) :
    ∃ c ∈ Set.Ioc w e.v, j.physicalConversion e.x c := by
  by_contra! ban
  exact renewed_exclusion g j init seen e (window.renew e.cap.2.1 ban)

end
end Gacs.Paper.Frontier.Cradle.Glass
