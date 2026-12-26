module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveCallerKeep
public import Gacs.Paper.Uniform.LiveReaderQuiet

@[expose] public section

namespace Gacs.Paper.Uniform.Live.TailRails
open Eleven Twelve Thirteen Seventeen Twenty Access Template Parity
open scoped Classical Template.Eval Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
variable {s : Level} {i : Ten.Input View} {x : Face} {z : ℕ}


/-- One scalar rail, entirely in the selected site's old bank. -/
def combined (x : Thread) (b : Bool) (r : Fin 3) :=
  x (Slot.box markedSlot b) ^^ x (Slot.box (Slot.vote r.val) b)

def checks (x : Thread) (b : Bool) (r : Fin 3) := x (Slot.box (Slot.check r.val) b)
def pulses (x : Thread) (b : Bool) (r : Fin 3) := x (Slot.box (Slot.vote r.val) b)
def held (x : Thread) (b : Bool) := x (Slot.box Slot.hold b)

def lanes (i : Ten.Input View) (o : Orders) :=
  weave i (visible o (fun j => (i.side j).head.live))

theorem idle (i : Ten.Input View) (b : Bool) :
    combined (lanes i {}) b = combined i.center.old.narrow b := by
  funext r
  fin_cases r <;> cases b <;> rfl

theorem tally (i : Ten.Input View) (b : Bool) :
    combined (lanes i Protection.tally) b = combined i.center.old.narrow b ∧
    checks (lanes i Protection.tally) b = combined i.center.old.narrow b := by
  constructor <;> funext r <;> fin_cases r <;> cases b <;> rfl

theorem install (i : Ten.Input View) (b : Bool) :
    checks (lanes i Protection.install) b = checks i.center.old.narrow b ∧
    pulses (lanes i Protection.install) b = checks i.center.old.narrow b := by
  constructor <;> funext r <;> fin_cases r <;> cases b <;> rfl

theorem distribute (x : Thread) (b : Bool) :
    Live.elect (combined x b) =
      (x (Slot.box markedSlot b) ^^ Live.elect (pulses x b)) := by
  unfold Live.elect combined
  change Live.majority (x (Slot.box markedSlot b) ^^ pulses x b 0)
    (x (Slot.box markedSlot b) ^^ pulses x b 1)
    (x (Slot.box markedSlot b) ^^ pulses x b 2) = _
  cases x (Slot.box markedSlot b) <;> cases pulses x b 0 <;>
    cases pulses x b 1 <;> cases pulses x b 2 <;> rfl

def result (s : Level) (cfg : Live.Config) (i : Ten.Input View) (march : Bool) :=
  (issueWith Recover.Receiver.program s cfg i false march).mail.narrow

def limit (s : Level) (cfg : Live.Config) := Frontier.Binary.width s.next + cfg.upperUtility

theorem protectedRow {cfg : Live.Config}
    (member : i.center.head.member = true)
    (on : Protection.begin ⟨s,i.center.head.addr,cfg.setup⟩ ≤ i.center.head.age)
    (off : i.center.head.age < Protection.endAt ⟨s,i.center.head.addr,cfg.setup⟩)
    (march : Bool) :
    result s cfg i march =
      lanes i (Protection.branch (limit s cfg) Recover.Receiver.program
        ⟨s,i.center.head.addr,cfg.setup⟩
        (i.center.head.age - Protection.begin ⟨s,i.center.head.addr,cfg.setup⟩)) := by
  dsimp only [result]
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ (le_trans (by have := stages s; omega)
    (le_trans (Nat.le_add_right s.process _) on))]
  dsimp only [rawIssue]
  rw [Protection.route,ite_eq_left (by rw [Bool.and_eq_true,decide_eq_true_eq];exact ⟨member,on,off⟩)]
  rfl

end
end Gacs.Paper.Uniform.Live.TailRails
