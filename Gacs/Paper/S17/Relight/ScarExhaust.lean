module

public import Gacs.Paper.S17.Relight.ScarClass
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. For any real early observation that is not an ordinary colony, produce a physical obstruction on the struck addresses or their immediate links. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}


namespace Urgent
variable (q : e.Urgent i v a b)
include q


theorem classify (f : funded j.s) (time : t ∈ Set.Icc v (v+109*j.s.high))
    (absent : ¬wholeOn j.r j.h e.y t) : e.Obstruction t := by
  let c := stateRow j.r j.h e.y t
  by_contra no
  have first := (le_self_add.trans q.land.near.le).trans (q.land.drySide.le.trans time.1)
  have info (k : ℕ) (on : k < j.s.Q) :
      (c k).kind = .member ∧ (c k).addr.val = (k:ℤ) := by
    by_cases z : e.scar k
    · have live : (c k).kind.live := by
        by_contra h
        exact no (.empty k on z h)
      have mem : (c k).kind = .member := by
        by_contra h
        exact no (.foreign k on z live h)
      exact ⟨mem,by by_contra h;exact no (.displaced k on z mem h)⟩
    have run := q.holdsOutside on z
    exact ⟨run.live t ⟨first,time.2⟩,q.still_at f on (run.until first time.2)⟩
  have live (k : ℕ) (on : k < j.s.Q) : (c k).kind.live := by rw [(info k on).1];trivial
  have dom : domain true c j.s.Q := by
    refine ⟨live,fun k on => ?_⟩
    by_cases edge : e.scar k ∨ e.scar (k+1)
    · have l := info k (by omega)
      have r := info (k+1) on
      have seen : e.atScar k := ⟨on,edge⟩
      refine join_regular (j.registered (x:=Nineteen.place j.s e.y k) (u:=t) l.1)
        (j.registered (x:=Nineteen.place j.s e.y (k+1)) (u:=t) r.1) ?_ ?_ ?_
      · rw [r.2,l.2,Nat.cast_add,Nat.cast_one]
      · exact by_contra fun h => no (.hue k seen l.1 r.1 h)
      · exact by_contra fun h => no (.skew k seen l.1 r.1 h)
    push Not at edge
    exact q.untouchedPair f on edge.1 edge.2 time
  have whole : cohort j.r j.h e.y t := by
    refine ⟨⟨dom,fun k on => ?_⟩,fun k on => ⟨(j.ground.letters _ (live k on)).1,(info k on).1⟩⟩
    change k < j.s.Q at on
    change (c k).addr.val % (j.s.Q:ℤ) = (k:ℤ)
    rw [(info k on).2,Int.emod_eq_of_lt (by omega) (by omega)]
  have fail : ¬onePeriodOn true c j.s.Q := fun d => absent ⟨whole.1,d,whole.2⟩
  have split : ∃ n, n+1 < j.s.Q ∧ ¬commonOn (c n) (c (n+1)) := by
    by_contra! h
    exact fail ⟨dom,h⟩
  apply fail
  refine rimPeriod dom (fun k on => (info k on).2) ?_
  intro k on tip
  by_cases z : e.scar k
  · by_contra! h
    exact no (.boundary k on z tip h whole split)
  exact q.tipEarly f on tip z time
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
