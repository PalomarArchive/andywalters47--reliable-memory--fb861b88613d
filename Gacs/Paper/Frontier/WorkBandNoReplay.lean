module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandEndCover

/-! §20.2. A post-decision occupied output has changed its tick. It cannot be captured strictly inside the same observed dwell. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Cycle
variable (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val} (e : j.Task)
   (b : Stretch j e.x lo hi pivot) {arg : Ten.Input j.U.S}

variable (init : j.startBirth) (date : e.u ∈ Set.Icc lo hi)
    (data : Two j e.x lo hi arg) (clean : j.proper arg)
    (home : arg.center = fromRow j.r j.h e.x e.u)
    (paid : lo + (lead j.s:Time)*j.s.high ≤ hi)
    (dry : j.clearBand e.x lo e.v)

variable (alive : (j.U.Tr arg).1.kind ≠ .vac)
include b date data clean home paid dry alive

theorem onTime : e.v ≤ splitEnd j.s hi := by
  let a := Ribbon.receiver305 goal
  have room := Assembly.receiver.room goal
  have up : j.undoomed e.x hi := fun _ on =>
    (gate_home goal e b data clean home on).trans (decide_eq_false alive)
  have previous : decoded j.r j.h e.x e.u = arg.center := e.before.2.2.trans home.symm
  have on := e.event.2.1
  rw [previous] at on
  have toggle : (j.U.Tr arg).1.tick = !arg.center.2.1.tick :=
    (Caller.event _ _ _ _ arg on).2 alive
  by_contra! slow
  have band : j.clearBand e.x lo (splitEnd j.s hi) :=
    fun y h q l r => dry y h q l (r.trans (add_le_add_left slow.le _))
  obtain ⟨c,next,stop,cap⟩ := postCut b room paid band up
  have dry' : j.clearBand e.x lo c :=
    fun y h q l r => band y h q l (r.trans (add_le_add_left stop _))
  have clip : Caller.Clip j e.x lo hi c pivot :=
    ⟨room,b.strip,paid,b.late,up,next.le,.inl stop,j.outer_rim dry',untilEnd b dry'⟩
  have old : arg.center.2.1.kind ≠ .vac := by rw [home,←e.before.2.2];exact e.event.2.1
  have exactResult := (Finish.native a j b data clean old alive clip cap).2
  have steady := Fourteen.throughout (right_discrete (decoded_grid j.r j.h j.gridline))
    e.event.2.2.1 (date.2.trans next.le) (stop.trans_lt slow)
  have live := e.event.2.1
  rw [← steady] at live
  have same := (exactResult.symm.trans (Nineteen.from_now j.gridline cap.1 live).symm).trans
    (steady.trans previous)
  have sameBit := congrArg (fun y : j.U.S => y.2.1.tick) same
  exact (Bool.not_eq_self _).mp (toggle.symm.trans sameBit)

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
