module

public import Ports.Filled
public import Calm24
public import Told24

/-! commonLatch, clear twin of `Ports.Steady.steady` (CLAUDE_1's proof): the strike hypotheses `near hit off` are
replaced by what they were used for, `calm : j.clearBand o d b`. `Deposit.Airing` names the strike date in its
field `off`; `AiringC` is the same structure with that field replaced by the band it was used for. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open Cradle.Glass Duet Duet.Any Loading Live.Recover Gap15
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}

/-- Twin of `Airing` without the strike date: what the last theorem on a visible neighbour asks at a date `t`,
with an undamaged band since `d`. -/
structure AiringC (e : j.Task) (o : ℤ) (d t : Time) : Prop where
  soon : MailTime.soon g j e t
  start : e.u ≤ d
  calm : j.clearBand o d t
  early : e.u+12000000000*halfRead j.s ≤ t
  room : d+100*j.s.high+12000000000*halfRead j.s ≤ t
  cell : ∃ x, belonging j.A o x t ∧ Uniform.Live.safe j.s (some (j.data x t).core.val.age.val) = true

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
variable {g : Goal} {j : MachineStage g} {e : j.Task} {k : Bool} {o : ℤ} {a b d f f' t v₀ : Time}

/-- **The neighbour shows one letter throughout a sample** in which all its cells may send. -/
theorem steady_calm (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (calm : j.clearBand o d b) (side : Ten.nearSide j.s.next.B e.x k o) (ab : a ≤ b)
    (soon : ∀ t ∈ Set.Icc a b, MailTime.soon g j e t) (start : e.u ≤ d)
    (early : e.u+12000000000*halfRead j.s ≤ a)
    (room : d+100*j.s.high+12000000000*halfRead j.s ≤ a) (ready : ∀ t ∈ Set.Icc a b, Ready j o t) :
    ∃ f, ∀ t ∈ Set.Icc a b, WorkBand.Cycle.Deposit.AiringC e o d t ∧ currentWord j.r j.h o f t ∧
      j.paints (decoded j.r j.h o t) (wordOf j o f) := by
  have air (t) (ht : t ∈ Set.Icc a b) : WorkBand.Cycle.Deposit.AiringC e o d t :=
    ⟨soon t ht,start,fun z reach u lo hi => calm z reach u lo (hi.trans (add_le_add_left ht.2 _)),early.trans ht.1,room.trans ht.1,(ready t ht).cell⟩
  have word (t) (ht : t ∈ Set.Icc a b) : ∃ f, currentWord j.r j.h o f t ∧ j.paints (decoded j.r j.h o t) (wordOf j o f) := by
    have A := air t ht
    obtain ⟨x,here,gate⟩ := A.cell
    exact (told_calm init wide A.calm side A.soon A.early A.room here gate).2
  obtain ⟨f,cf,_⟩ := word a ⟨le_rfl,ab⟩
  refine ⟨f,fun t ht => ?_⟩
  obtain ⟨f',cf',ef'⟩ := word t ht
  have same := same_word ht.1 (fun s hs => (ready s ⟨hs.1.le,hs.2.trans ht.2⟩).no_capture) cf cf'
  subst same
  exact ⟨air t ht,cf',ef'⟩

#print axioms steady_calm
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
