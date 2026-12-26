module

public import Gacs.Paper.Frontier.Reach
public import Gacs.Paper.Frontier.IgnitionBoot
public import Gacs.Paper.Frontier.BirthShape

/-! On a first guarded capture the instruction required by §14.8 is
the fresh encoded latent control. This one physical print has two
uses, activation and the §21.5 facing countdown. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Ignition
abbrev Printed : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val),
    j.startBirth → WorkBand.Cycle.MailTime.seen g j →
    Stage.evaluated Assembly.receiver g j →
    ∀ x t, j.startCapture x t → WorkBand.Cycle.Entry j x t →
      ∃ b : Bool, ((Assembly.receiver.design g).cell (j.n+1)
        (content j.r.tracks (block j.s j.L j.h x t))).2 = Control.Natal.print j.s.next b

def QuickGoal : Prop :=
  Printed → boot ∧
  ∀ g (j : Stage (Assembly.receiver.design g) g.val),
    j.startBirth → WorkBand.Cycle.MailTime.seen g j →
    Stage.evaluated Assembly.receiver g j →
    ∀ ok : reliable (Assembly.receiver.design g).orbit j.trial (j.n+1) j.w,
      (j.riseAfter ok).startQuick
end Ignition

end
end Gacs.Paper.Frontier
