module

public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandDecodeSlot
public import Gacs.Paper.Frontier.WorkBandFirstTrial

/-! §§18–20. The logical answer is derived at the first safe trial of the physical log. The open issue at this boundary is which actual mail bits and pins reach Compute. -/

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

variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)

def MailCut :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    ∃ l, Channels j e l ∧
      ∀ i, First j l i → ∀ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) →
        e.u ≤ hi → seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v →
        presented (Ribbon.receiver305 goal) j e.x (seedAt j.s e.u) hi e.u (l.msg i)

theorem fromMail (init : j.startBirth) (service : DecodeSlot goal j)
    (mail : MailCut goal j) : SeenTogether goal j := by
  intro e clear guard hi b before margin last
  have room := Assembly.receiver.room goal
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover room init)
  have entry := entering j e safe
  have cost := fundedStart j e room init clear
  have date : e.u ∈ Set.Icc (seedAt j.s e.u) hi :=
    ⟨le_self_add.trans (seed_date cost).le,before⟩
  obtain ⟨l,channel,frozen⟩ := mail e clear guard
  obtain ⟨i,first⟩ := channel.first
  have ports := preservesPorts (Ribbon.receiver305 goal) j b date entry.1 (taskOld goal e init) (l.msg i)
    (frozen i first hi b before margin last)
  refine ⟨_,nearAt j e (l.msg i).time,service.present goal j e.x e.u hi entry
    cost before b margin,nearClean (channel.date i),ports.trans (channel.sees goal init first),?_⟩
  have time := channel.early i
  exact fun _ => ⟨_,time.1,time.2,rfl⟩

/-- Joint sufficient conditions on one and the same fixed installation. -/
theorem cleanFromMachine
    (init : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth)
    (slot : ∀ g (j : Stage (Assembly.receiver.design g) g.val), DecodeSlot g j)
    (mail : ∀ g (j : Stage (Assembly.receiver.design g) g.val), MailCut g j) :
    Target Assembly.receiver :=
  cleanJoin init (fun g j => DecodeSlot.delivery g j (slot g j))
    (fun g j => fromMail g j (init g j) (slot g j) (mail g j))

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
