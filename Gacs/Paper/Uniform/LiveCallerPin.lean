module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveCallerTransfer

/-! §§10,19.11. At a genuine pending local command the narrow register follows the codec once the guarded mailbox is accounted for. Every operand is read from the old masked view, including both peer directions. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

namespace PulseIO
open Parity Parity.Pulse Parity.Pulse.BusRun Twenty
variable {w : Visit} {j : Fin 3} {k r t : ℕ}

def operand (q : Ten.Input View) (a : Ref) :=
  if absent (fun j => (q.side j).head.live) a then false else lines (atSide q a.1) a.2

theorem ground (q : Ten.Input View) {r : Ref} (h : own r.2) (l : r.1 = none) :
    operand q r = q.center.old.narrow r.2 := by
  have y : Ribbon.stored r.2 = true := decide_eq_true (Or.inl (Pulse.bound h))
  simp [operand,absent,l,atSide,lines,feed,y]

theorem side (q : Ten.Input View) {r : Ref} (h : own r.2) {j : Bool} (l : r.1 = some j)
    (live : (q.side j).head.live = true) :
    operand q r = (q.side j).old.narrow r.2 := by
  have y : Ribbon.stored r.2 = true := decide_eq_true (Or.inl (Pulse.bound h))
  simp [operand,absent,l,atSide,lines,feed,y,live]

theorem pin (q : Ten.Input View) (s : Level) (o : Orders) (b : own k)
    (m : o.move k = none) :
    weave q (visible (Live.merge (mirror (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports q View.card) {})) o)
      (fun j => (q.side j).head.live)) k =
      actBit (operand q) (q.center.old.narrow k) (o.action k) := by
  obtain ⟨e,h,y⟩ := (link s (ports q View.card) b).mirror.row m
  have f : Ribbon.stored k = true := decide_eq_true (Or.inl (Pulse.bound b))
  unfold operand
  simp [weave,f,visible,h,e,y,screened]

/-- The same reading for a bare row, as the protected arm issues it. -/
theorem armPin (q : Ten.Input View) (o : Orders) (b : own k) (p : o.put = none)
    (m : o.move k = none) :
    weave q (visible o (fun j => (q.side j).head.live)) k =
      actBit (operand q) (q.center.old.narrow k) (o.action k) := by
  have f : Ribbon.stored k = true := decide_eq_true (Or.inl (Pulse.bound b))
  unfold operand
  simp [weave,f,visible,p,m,screened]

theorem run {u : Need} (q : Ten.Input View) (s : Level) (aux : ℕ) (advance : Bool)
    (member : q.center.head.member = true) (day : s.process ≤ q.center.head.age)
    (job : selected s ⟨.guarded,305,aux⟩ q = {pending := some u})
    (out : ¬(Protection.begin (⟨s,q.center.head.addr,305⟩ : Visit) ≤ q.center.head.age ∧
      q.center.head.age < Protection.endAt (⟨s,q.center.head.addr,305⟩ : Visit)))
    (b : own k) (m : (scalarJob u (Recover.Receiver.program u).narrow).move k = none) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false advance).mail.narrow k =
      actBit (operand q) (q.center.old.narrow k)
        ((scalarJob u (Recover.Receiver.program u).narrow).action k) := by
  have past : s.compute ≤ q.center.head.age := by have := stages s;omega
  have close : (clock s q.center.head.age).closing = false := decide_eq_false (by omega)
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ past]
  dsimp only [rawIssue]
  unfold selected at job
  rw [job]
  simp only [member,ite_true,hold,close,Bool.false_and,Bool.false_eq_true,ite_false,
    show (Reading.guarded == Reading.guarded) = true from rfl,Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ past,Protection.outside out]
  exact pin q s _ b m

end PulseIO

end
end Gacs.Paper.Uniform.Live.Caller

