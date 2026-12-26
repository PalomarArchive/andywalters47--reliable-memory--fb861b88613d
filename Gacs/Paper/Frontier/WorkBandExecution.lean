module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandPaidReader

/-! §§19–20. At the actual decision reached from entry, the receiver computes one physical word, with a proved return or exit. A common receipt pins precisely the same visible input, without imposing a second requirement on hidden fields. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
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
open Stage.Pending Loading


variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val}
    (e : j.Task)

/-- Direct support, without requiring either neighbour to be correct. -/
theorem realDecision (init : j.startBirth) (clear : e.clearWork) :
    ∃ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) ∧ e.u ≤ hi ∧
      seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi ∧ hi ≤ e.v ∧
      ∃ out, Wired g e out (atMachine (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi) ∧
        out.input.center = fromRow j.r j.h e.x e.u ∧ Ten.clean j.U.L out.input := by
  let a := Ribbon.receiver305 g
  have room := Assembly.receiver.room g
  obtain ⟨h,b,date,paid,last⟩ := firstHigh j e room init clear
  have cap := Post.firstCut a j e room init
  have home := (machineHome a j b date cap (taskOld g e init)).trans (Nineteen.retained_at j.gridline cap.self).symm
  have good := machineClean a j (o:=e.x) (lo:=seedAt j.s e.u) (hi:=h)
  obtain ⟨out,wired⟩ := localExchange g e b init date (actualFeeds a j b) good home paid clear last
  exact ⟨h,b,date.2,paid,last,out,wired,(congrArg Ten.Input.center wired.1).trans home,
    wired.1.symm ▸ good.1⟩

/-- Without a wide guard a work record is still owed. With the wide guard
the very same record reads the simultaneous receipt at the first safe trial. -/
theorem realRun (init : j.startBirth) (clear : e.clearWork)
    (logs : Twenty.guarded j.r j.h e.x e.a true → Log j.s j.L.S)
    (channels : ∀ w, Channels j e (logs w))
    (visible : ∀ w, Shown g e (logs w)) :
    ∃ out, Run Assembly.receiver g e out ∧
      ∀ w i, First j (logs w) i → out.input = nearAt j e ((logs w).msg i).time := by
  obtain ⟨hi,b,after,cost,last,out,wired,home,valid⟩ := realDecision g e init clear
  by_cases wide : Twenty.guarded j.r j.h e.x e.a true
  · obtain ⟨i,fi⟩ := (channels wide).first
    let m := (logs wide).msg i
    let x := nearAt j e m.time
    have ports := (congrArg (j.sees) wired.1).trans
      ((visible wide i fi hi b after cost last).trans ((channels wide).sees g init fi))
    have five := asSeen Assembly.receiver g e out ports wired.2.1
    have date := (channels wide).date i
    refine ⟨{out with input := x},composed Assembly.receiver g e _ init ((beforeNext j e date).trans e.before.2.2)
      (nearClean date) five ?_,?_⟩
    · intro _
      have time := (channels wide).early i
      exact ⟨m.time,time.1,time.2,rfl⟩
    intro w k fk
    have same := First.unique fi fk
    subst k
    rfl
  exact ⟨out,composed Assembly.receiver g e out init home valid wired.2.1
    (fun h => (wide h).elim),fun h => (wide h).elim⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
