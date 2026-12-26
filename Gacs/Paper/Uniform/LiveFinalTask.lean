module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveFinalBand
public import Gacs.Paper.Uniform.LiveFinalLeg

@[expose] public section

namespace Gacs.Paper.Uniform.Live.TailRails
open Eleven Twelve Thirteen Seventeen Twenty Access Template Parity
open scoped Classical Template.Eval Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
variable {s : Level} {i : Ten.Input View} {x : Face} {z : ℕ}


open Systematic

def run (s : Level) (i : Ten.Input View) (q : Task) (march : Bool) :=
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports i View.card) {}
  lanes i (merge (mirror (carrying s i q.leg (q.assign o) march).2) {})

def station (s : Level) (i : Ten.Input View) (cfg : Config) : Visit :=
  ⟨s,i.center.head.addr,cfg.setup⟩

theorem exposed {cfg : Live.Config} {q : Task}
    (member : i.center.head.member = true) (mode : cfg.mode = .guarded)
    (late : s.process ≤ i.center.head.age)
    (off : ¬(Protection.begin (station s i cfg) ≤ i.center.head.age ∧
      i.center.head.age < Protection.endAt (station s i cfg)))
    (job : (station s i cfg).issue cfg.upperUtility i.center.head
      i.center.old.votes.order = q) (free : q.pending = none) (march : Bool) :
    result s cfg i march = run s i q march := by
  have closed : (clock s i.center.head.age).closing = false := decide_eq_false (by omega)
  have day : s.compute ≤ i.center.head.age := by have := stages s;omega
  unfold station at off job
  dsimp only [result]
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ day]
  dsimp only [rawIssue]
  rw [Protection.route,ite_eq_right (by rw [Bool.and_eq_true,decide_eq_true_eq];exact fun h => off h.2)]
  rw [job]
  simp only [member,mode,show (Reading.guarded == Reading.guarded) = true from rfl,ite_true,Bool.false_and,hold,closed,Bool.false_eq_true,ite_false,
    free,Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ day]
  rfl

theorem leg (s : Level) (i : Ten.Input View) (march b : Bool) (l : Option Leg)
    (safe : Proc.avoids l (Slot.box Slot.hold b)) :
    held (run s i (Live.copy l) march) b = held i.center.old.narrow b := by
  let k := Slot.box Slot.hold b
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports i View.card) {}
  let z := (carrying s i l o march).2
  have info : Proc.action z k = Mail.idle :=
    (Proc.courier o s i l march safe).trans (Gacs.Paper.Uniform.Live.Deck23.spared _ _ _ _ (by decide))
  have g := Prod.mk.inj info
  have head : sharedSlot k = true := by cases b <;> decide
  have here : Ribbon.stored k = true := by cases b <;> decide
  have a : z.move k = none := g.1
  have c : z.action k = .keep := g.2
  change weave i (visible (merge (mirror z) {}) (fun d => (i.side d).head.live)) k =
    i.center.old.narrow k
  simp [weave,visible,merge,mirror,a,c,head,here,actBit,screen]

theorem rest (s : Level) (i : Ten.Input View) (march b : Bool) :
    held (run s i blank march) b = held i.center.old.narrow b :=
  leg s i march b none (by intro _ h;cases h)

/-- The leave order never writes Hold. -/
theorem wiped (v : Visit) (t : ℕ) (i : Ten.Input View) (march b : Bool) :
    held (run v.s i (v.wipe t) march) b = held i.center.old.narrow b := by
  rw [Visit.wipe]
  by_cases head : t/v.s.Q = 0
  · simp only [head,BEq.rfl,ite_true]
    let k := Slot.box Slot.hold b
    let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf v.s (ports i View.card) {}
    let z := (o.constant Slot.buffer false).constant Slot.redun false
    have g := Prod.mk.inj (Gacs.Paper.Uniform.Live.Deck23.spared v.s (ports i View.card) Slot.hold b (by decide))
    have m : z.move k = none := g.1
    have op : z.action k = .keep := by cases b <;> exact g.2
    have owner : sharedSlot k = true := by cases b <;> decide
    have here : Ribbon.stored k = true := by cases b <;> decide
    change weave i (visible (merge (mirror z) {}) (fun j => (i.side j).head.live)) k =
      i.center.old.narrow k
    simp [weave,visible,merge,mirror,m,op,owner,here,actBit,screen]
  simp only [beq_iff_eq,head,ite_false]
  split
  · exact rest v.s i march b
  exact rest v.s i march b

end
end Gacs.Paper.Uniform.Live.TailRails
