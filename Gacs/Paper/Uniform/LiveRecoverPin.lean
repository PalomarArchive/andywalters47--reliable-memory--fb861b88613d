module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveOutside
public import Gacs.Paper.Uniform.LiveCallerPin
public import Gacs.Paper.Uniform.LiveRecoverDispatch

/-! §§9, 19.1. A pending scalar decode reads the real, old, masked pins before the closing Process ballot. No assumption on a future vote or the preceding period. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

namespace PulseIO
open Parity Parity.Pulse Parity.Pulse.BusRun Twenty
variable {w : Visit} {j : Fin 3} {k r t : ℕ}

theorem readerPin {u : Need} (q : Ten.Input View) (s : Level) (aux : ℕ) (advance : Bool)
    (member : q.center.head.member = true) (past : s.compute ≤ q.center.head.age)
    (day : q.center.head.age + 1 < s.process)
    (job : selected s ⟨.guarded,305,aux⟩ q = {pending := some u})
    (b : own k) (m : (scalarJob u (Recover.Receiver.program u).narrow).move k = none) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false advance).mail.narrow k =
      actBit (operand q) (q.center.old.narrow k)
        ((scalarJob u (Recover.Receiver.program u).narrow).action k) := by
  have close : (clock s q.center.head.age).closing = false := decide_eq_false (by omega)
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ past]
  dsimp only [rawIssue]
  unfold selected at job
  rw [job,Protection.before (show q.center.head.age < s.process by omega)]
  simp only [member,ite_true,hold,close,Bool.false_and,Bool.false_eq_true,ite_false,
    show (Reading.guarded == Reading.guarded) = true from rfl,Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ past]
  exact pin q s _ b m


theorem readerTick (q : Ten.Input View) (d : Control.D s) (m : Memory)
    (center : q.center.head = face d m.fresh) (prior : q.center.old = m)
    (live : d.kind = .member) (t aux i l b u : ℕ) (advance : Bool)
    (start : s.compute ≤ t) (end' : t+1 < s.process) (age : d.core.val.age.val = t)
    (addr : d.core.val.addr.val = (i:ℤ))
    (scheduled : (⟨s,i,305⟩ : Visit).compute (clock s t) =
      (⟨s,i,305⟩ : Visit).comp true l b u)
    (ok : own k) (free :
      (Recover.Receiver.program ⟨s,i,u,.complement,true,whole l,whole b⟩).narrow.move k = none) :
    (issueWith Recover.Receiver.program s ⟨.guarded,305,aux⟩ q false advance).mail.narrow k =
      actBit (operand q) (m.narrow k)
        ((Recover.Receiver.program ⟨s,i,u,.complement,true,whole l,whole b⟩).narrow.action k) := by
  have member : q.center.head.member = true := by rw [center];exact decide_eq_true live
  have now : q.center.head.age = t := by rw [center];exact age
  have pos : q.center.head.addr = i := by rw [center];exact addr
  have job : selected s ⟨.guarded,305,aux⟩ q =
      {pending := some ⟨s,i,u,.complement,true,whole l,whole b⟩} := by
    rw [selected,Visit.issue,pos,now,member]
    dsimp only
    rw [ite_eq_right (by omega : ¬(s.process ≤ t ∧ t < s.growing))]
    exact scheduled
  rw [readerPin q s aux advance member (by omega) (by omega) job ok free,prior];rfl

end PulseIO
end
end Gacs.Paper.Uniform.Live.Caller


