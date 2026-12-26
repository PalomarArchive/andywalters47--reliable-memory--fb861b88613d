module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandStamped
public import Gacs.Paper.Frontier.WorkBandChoice
public import Gacs.Paper.Frontier.WorkBandStartOver

/-! §19.12 → §20.2. The continuing or retiring decision is the one issued by the interpreter at all addresses. For a continuing episode separate the residual physical end geometry from that decision. In particular none of these geometry conditions assume the contents of the new word. -/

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

def carried (arg : Ten.Input j.U.S) : j.U.S :=
  (Finish.toss (Ribbon.receiver305 goal) j e.x lo hi, j.U.Tr arg)

structure Landing (e : j.Task) (lo hi : Time) : Prop where
  margin : lo+(lead j.s:Time)*j.s.high ≤ hi
  first : hi ≤ e.v
  last : e.v ≤ splitEnd j.s hi ∨ WindowCost.protectedPrefix j e.x hi e.v
  dry : j.rimClear e.x lo e.v
  safe : j.pitchGuard e.x lo e.v
  row : candidate j.r j.h e.x e.v

variable (data : Two j e.x lo hi arg) (clean : j.proper arg)
include b data clean

theorem gate (on : i < j.s.Q) :
    (stateRow j.r j.h e.x hi i).doomed = decide (arg.center.2.1.kind = .vac ∨ (j.U.Tr arg).1.kind = .vac) := by
  have eq := retire (Ribbon.receiver305 goal) j b data on
  rw [Finish.issuedExact (Ribbon.receiver305 goal) j clean] at eq
  exact eq

theorem gate_present (old : arg.center.2.1.kind ≠ .vac) (on : i < j.s.Q) :
    (stateRow j.r j.h e.x hi i).doomed = decide ((j.U.Tr arg).1.kind = .vac) := by
  simpa only [old,false_or] using gate goal e b data clean on

theorem gate_home (home : arg.center = fromRow j.r j.h e.x e.u) (on : i < j.s.Q) :
    (stateRow j.r j.h e.x hi i).doomed = decide ((j.U.Tr arg).1.kind = .vac) := by
  apply gate_present goal e b data clean _ on
  rw [home,←e.before.2.2]
  exact e.event.2.1

theorem ending (init : j.startBirth) (old : arg.center.2.1.kind ≠ .vac)
    (alive : (j.U.Tr arg).1.kind ≠ .vac) (endAt : Landing (goal:=goal) e lo hi) :
    let z := carried (lo:=lo) (hi:=hi) goal e arg
    Twenty.finish j.r j.h e.x e.a e.v z ∧
      Ribbon.encoded (p:=(Ribbon.receiver305 goal).frame) (n:=j.n)
        (Ribbon.receiver305 goal).scale (block j.s j.L j.h e.x e.v) z := by
  intro z
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room goal) init)
  have paid : 0 < Nineteen.lookback j.s := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have cap := Twenty.captured_final j.gridline safe e.openAt e.event (z:=e.v)
    ⟨le_rfl,lt_add_of_pos_right _ (by positivity),endAt.row,fun _ h k => (h.not_ge k).elim⟩
  have up : j.undoomed e.x hi := fun i on =>
    (gate_present goal e b data clean old on).trans (decide_eq_false alive)
  have clip : Caller.Clip j e.x lo hi e.v pivot :=
    ⟨Assembly.receiver.room goal,b.strip,endAt.margin,b.late,up,endAt.first,endAt.last,endAt.dry,endAt.safe⟩
  exact ⟨Finish.stamped (Ribbon.receiver305 goal) j b data clean old alive clip cap e.a,
    Finish.encoded (Ribbon.receiver305 goal) j b data clean old alive clip cap⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
