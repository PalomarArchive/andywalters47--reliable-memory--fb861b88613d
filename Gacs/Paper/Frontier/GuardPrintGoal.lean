module

public import Gacs.Paper.Frontier.TimeRelayGoal
public import Gacs.Paper.Frontier.Shelter
public import Gacs.Paper.Frontier.ReceiptSideGoal

/-! §19.12 and §20.2. Two independent consumers of the former
all-reads equality. Check the transition on the physical votes and the
two actual ports, and prove non-vacancy where the sampler needs it.
Commit is a verbatim copy of the existing finishIsland premise. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GuardPrint
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending Stage.Ballot WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

abbrev Commit (run : GTargets.actual) :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task) (_wet : e.Struck)
    (init : j.startBirth),
    let w := Shelter.select e run init (Shelter.canonical e run init)
    Twenty.finish j.r j.h e.x e.a e.v (Shelter.projected g e w)

def Physical : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)
    (s : Shelter.Slice), j.startBirth → Twenty.Clock j.r j.h j.c j.M →
    Twenty.finish j.r j.h e.x e.a e.v (Shelter.projected g e s) →
    (Twenty.guarded j.r j.h e.x e.a true → Shelter.door g e s) →
      (∃ w : Work (Assembly.receiver.design g).program (Assembly.receiver.frame g j.n)
          j.r j.h e.x e.a e.u e.v, Twenty.guarded j.r j.h e.x e.a true →
        ∀ cfg law, Twenty.commonRead j.r j.h e.x e.a e.v e.u
          (evaluation (Assembly.receiver.design g).program (Assembly.receiver.frame g j.n)
            j.r j.h cfg law e.before w)) ∧
      (Twenty.guarded j.r j.h e.x e.a true → MailTime.fast g j e)

def Pulse : Prop := ∀ run : GTargets.actual, Commit run → Time19.ClockCopy

def Signal : Prop := ∀ run : GTargets.actual, Commit run → Time19.GClock →
  Time19.Seeded → Time19.Draw Time19.patient

def Filled : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task) (h : Time),
    j.startBirth → Time19.Occupied g e → Time19.EarlyHit g e →
    Time19.Restored e h → Time19.GClock →
    ∀ s : Shelter.Slice, Twenty.finish j.r j.h e.x e.a e.v (Shelter.projected g e s) →
    (atMachine (Ribbon.receiver305 g) j e.x (Time19.afterStorm e) h).center.2.1.kind ≠ .vac

end
end Gacs.Paper.Frontier.GuardPrint

