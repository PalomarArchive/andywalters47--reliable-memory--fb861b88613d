module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandAllJobs
public import Gacs.Paper.Frontier.WorkBandRunChecks
public import Gacs.Paper.Frontier.StartFloor

/-! §§16.4, 19.5, 20.2. The installation carries out every decode in each of the three repetitions. Only early activation on simulated levels and the physical simultaneous read are still needed in the clean cycle. -/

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

theorem decodeOn (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) :
    DecodeSlot g j :=
  fun _ _ _ _ _ _ b _ l _ _ => .inl (suppliedSlot (Ribbon.receiver305 g) j b l)

theorem cleanFromReceiver
    (init : ∀ g (j : Stage (Assembly.receiver.design g) g.val), 0 < j.n → j.startBirth)
    (mail : ∀ g (j : Stage (Assembly.receiver.design g) g.val), MailCut g j) :
    Target Assembly.receiver :=
  cleanFromMachine (fun a level => Stage.start_from_higher (init a level)) decodeOn mail

/-- Even without any mail hypothesis, the receiver pays both clear clock bounds. -/
theorem realProgress (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
    (init : 0 < j.n → j.startBirth) : Progress j :=
  progress g j (Stage.start_from_higher init)
    (Delivery.keeps g j (DecodeSlot.delivery g j (decodeOn g j)))

theorem bottomProgress (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
    (b : j.n = 0) : Progress j :=
  realProgress g j (fun positive => (positive.ne' b).elim)

theorem First.unique {D : Design} {δ : ℝ} {s : Stage D δ}
    {l : Log s.s s.L.S} {i k : Fin l.count} (a : First s l i) (b : First s l k) : i = k :=
  le_antisymm (not_lt.mp (fun h => a.2 _ h b.1)) (not_lt.mp (fun h => b.2 _ h a.1))

/-- Only the visible ports have to match the first safe simultaneous receipt.
The data are determined by the actual banks at Compute. -/
def Shown (l : Log j.s j.L.S) :=
  ∀ i, First j l i → ∀ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) →
    e.u ≤ hi → seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v →
    j.sees (atMachine (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi) =
    j.sees (intended j e (l.msg i))

theorem showPorts (init : j.startBirth) (clear : e.clearWork)
    {l : Log j.s j.L.S}
    (sent : ∀ i, First j l i → ∀ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) →
        e.u ≤ hi → seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v →
        presented (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi e.u (l.msg i)) :
    Shown g e l := by
  intro i good hi b after cost last
  have paid := fundedStart j e (Assembly.receiver.room g) init clear
  have cap := Post.firstCut (Ribbon.receiver305 g) j e (Assembly.receiver.room g) init
  exact preservesPorts (Ribbon.receiver305 g) j b ⟨le_self_add.trans (seed_date paid).le,after⟩
    cap (taskOld g e init) (l.msg i) (sent i good hi b after cost last)

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
