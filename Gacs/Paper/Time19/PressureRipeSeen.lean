module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Frontier.CradleRead
public import Gacs.Paper.Lift21.Scored
public import Gacs.Paper.Time19.Funded
public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CorridorCover
public import Gacs.Paper.Frontier.CorridorGoal
public import Gacs.Paper.Frontier.CorridorInk
public import Gacs.Paper.Time19.PressureRipeApart
public import Gacs.Paper.Time19.PressureRipeFreshGoal
public import Gacs.Paper.Time19.PressureRipeGoal
public import Gacs.Paper.Time19.PressureRipeGuard
public import Gacs.Paper.Time19.PressureTrioErase
public import Gacs.Paper.Time19.PressureTrioFirstReceiver
public import Gacs.Paper.Time19.PressureTrioIssued
public import Gacs.Paper.Time19.PressureTrioVacancy
public import Gacs.Paper.Time19.PressureTrioWake
public import Gacs.Paper.Time19.PressureTrioWakeGoal
public import Gacs.Paper.Time19.PressureTrioWins

@[expose] public section

-- kept: only what the growth proof uses
namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
namespace Ripe
variable {g : Goal} {e : Round g} {o c y : ℤ} {u t a b v : Time} {i : ℕ} {d : Bool}

theorem seen : Seen := by
  intro g e o v space after run cap d ink
  have now : Nineteen.last e.j.r e.j.h o v v := by
    have pos : 0 < (Nineteen.lookback e.j.s:Time) := by
      have width : 0 < e.j.s.Q := by have := (stages e.j.s).1;omega
      have span := (scales_pos e.j.s.plan.large e.j.s.n).2.2
      unfold Nineteen.lookback
      positivity
    exact ⟨le_rfl,lt_add_of_pos_right _ pos,cap.1,fun _ lo hi => (lo.not_ge hi).elim⟩
  have decodedHere := (Nineteen.at_last e.j.r e.j.h e.j.gridline now
    (clean (e:=e) space run.2.2.1) run.only).trans
    (raw_at e.j.r e.j.h e.j.gridline cap)
  have word := decodedHere.trans (Cradle.foundWord g e.j o v d ink)
  have live : e.j.U.L.present (decoded e.j.r e.j.h o v) := by
    have resting : e.j.U.L.present (Start.LiftSlot.asleep e.j.s
        (e.j.r.tracks.hue (Nineteen.block e.j.s e.j.L e.j.h o v))) := (idle e.j.s.next _).property
    exact (congrArg e.j.U.L.present word).mpr resting
  refine ⟨o,v,e.j.U.display (decoded e.j.r e.j.h o v),space.1,space.2,after,run.2.2.1,?_⟩
  rw [see_hist]
  change e.j.U.paint (decoded e.j.r e.j.h o v) = _
  exact ite_eq_left live

end Ripe

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
