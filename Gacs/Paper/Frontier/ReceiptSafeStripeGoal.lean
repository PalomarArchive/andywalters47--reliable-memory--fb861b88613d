module

public import Gacs.Paper.Frontier.FloorMove
public import Gacs.Paper.S19.Continuity

/-! §§19.5, 20.7. For any potential donor in the two-sided
receive test, the direct reserve can fail for a short time.
Allow one additional interval without a complete member cohort.
Neither gap must be located in advance. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

def LossBand (y : ℤ) (c t : Time) : Prop :=
  ∀ u ∈ Set.Icc c t, ∀ v ∈ Set.Icc c t,
    ¬cohort j.r j.h y u → ¬cohort j.r j.h y v → v < u + 61000000*j.s.high

def SpanGoal : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)
    (d : Bool) (y : ℤ) (c t : Time), j.startBirth →
    Twenty.guarded j.r j.h e.x e.a true → Ten.nearSide j.s.next.B e.x d y →
    e.a ≤ c → c ≤ t → t ≤ e.v → captures j.r j.h y c → LossBand g j y c t →
    linkedDates j.r j.h y c t ∧
      ((∀ z ∈ Set.Ioc c t, candidate j.r j.h y z → members j.r j.h y z →
          ¬highRow j.r j.h y z) →
        ∀ w ∈ Set.Icc c t, decoded j.r j.h y w =
          Nineteen.content j.r.tracks (Nineteen.block j.s j.L j.h y c))

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
