module

public import Gacs.Paper.Time19.GuardedEnd

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

open Stage.WindowCost Stage.WindowCost.LiveWindow FinishSpan
variable {b d y : Time} {n i k : ℕ}

open WorkBand.Cycle WorkBand.Loading

theorem fromStamp : FromStamp := by
  intro sound g j e h init live late dry safe interval
  obtain ⟨b,date,paid,last⟩ := interval
  let a := Ribbon.receiver305 g
  have room := Assembly.receiver.room g
  have cap := Post.firstCut a j e room init
  have home := (machineHome a j b date cap (taskOld g e init)).trans (Nineteen.retained_at j.gridline cap.self).symm
  have good := machineClean a j (o:=e.x) (lo:=seedAt j.s e.u) (hi:=h)
  let arg := atMachine a j e.x (seedAt j.s e.u) h
  have old : arg.center.2.1.kind ≠ .vac := by
    change (atMachine a j e.x (seedAt j.s e.u) h).center.2.1.kind ≠ .vac
    rw [home];change (fromRow j.r j.h e.x e.u).2.1.kind ≠ .vac
    rw [← e.before.2.2];exact e.event.2.1
  have data := actualFeeds a j b
  have final := liveTerminal g e init live
  have alive : (j.U.Tr arg).1.kind ≠ .vac := by
    intro gone
    have bye : Doom.agreed j e.x h :=
      fun _ on => (Cycle.gate g e b data good on).trans (decide_eq_true (.inr gone))
    have pos : 0 < (Nineteen.lookback j.s:Time) := by
      have := (stages j.s).1
      have := (scales_pos j.s.plan.large j.s.n).2.2
      unfold Nineteen.lookback
      positivity
    exact expiry j e b room init date.2 last paid dry bye
      ⟨_,le_rfl,lt_add_of_pos_right _ pos,final⟩
  have up : j.undoomed e.x h := fun _ on =>
    (Cycle.gate_home g e b data good home on).trans (decide_eq_false alive)
  have lower := b.strip.elapsed b.room (seed_date late) paid cap.2.1.now.2 b.late
  have stop : protectedPrefix j e.x h e.v := by
    apply guardedEnd sound e b.strip (Doom.lateEnough paid) b.late dry safe b.room lower
    intro c pos short next
    have previous : decoded j.r j.h e.x e.u = arg.center := e.before.2.2.trans home.symm
    have on := e.event.2.1
    rw [previous] at on
    have toggle : (j.U.Tr arg).1.tick = !arg.center.2.1.tick :=
      (Caller.event _ _ _ _ arg on).2 alive
    have clip : Caller.Clip j e.x (seedAt j.s e.u) h c (j.s.Q/2) :=
      ⟨room,b.strip,paid,b.late,up,pos.1.le,.inr short,
        fun y p q l r => dry y p q l (r.trans pos.2.le),
        fun i p w d => safe i p w ⟨d.1,d.2.trans pos.2.le⟩⟩
    have exactResult := (Finish.native a j b data good old alive clip next).2
    have steady := Fourteen.throughout (right_discrete (decoded_grid j.r j.h j.gridline))
      e.event.2.2.1 (date.2.trans pos.1.le) pos.2
    have here := e.event.2.1
    rw [← steady] at here
    have same := (exactResult.symm.trans (Nineteen.from_now j.gridline next.1 here).symm).trans
      (steady.trans previous)
    have sameBit := congrArg (fun y : j.U.S => y.2.1.tick) same
    exact (Bool.not_eq_self _).mp (toggle.symm.trans sameBit)
  have code := ending g e b data good init old alive ⟨paid,last,.inr stop,dry,safe,final⟩
  exact appears g e _ rfl code.2

theorem noOverwrite : NoOverwrite := fromStamp stamp

end
end Gacs.Paper.Frontier.Time19
