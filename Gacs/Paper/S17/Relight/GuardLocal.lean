module

public import Finish.RowOn
public import Gacs.Paper.S17.Relight.GuardAlign

/-! §17.2. Sufficient local test at the first opening of the recovery budget, including edge hits. Only the tested scar and its incident links must be inspected. -/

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



/-- For a strike at a tip, check the age of just that tip.
Away from the ends there are no numerical age checks. -/
structure Rejoined (e : j.RecoveryWindow) (t : Time) : Prop where
  filled : ∀ k < j.s.Q, e.scar k → member j.A (Nineteen.place j.s e.y k) t
  seams : ∀ k, k+1 < j.s.Q → e.scar k ∨ e.scar (k+1) → joint j.A e.y t k
  tip : ∀ k < j.s.Q, e.scar k → k=0 ∨ k+1=j.s.Q →
    (stateRow j.r j.h e.y t k).age.on+j.s.Q < j.s.U-1

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- All pitches elsewhere, all addresses, membership, liveness
and agreement on a single period follow on the actual history. -/
theorem local_members (f : funded j.s) (time : t ∈ Set.Icc v (v+109*j.s.high))
    (hit : e.Rejoined t) : wholeOn j.r j.h e.y t := by
  let c := stateRow j.r j.h e.y t
  have m (k : ℕ) (on : k < j.s.Q) : member j.A (Nineteen.place j.s e.y k) t := by
    by_cases h : e.scar k
    · exact hit.filled k on h
    exact (q.holdsOutside on h).live t ⟨(q.live on h).first.trans
      (q.land.drySide.le.trans time.1),time.2⟩
  have d : domain true c j.s.Q := by
    refine ⟨fun k on => ?_,fun k ok => ?_⟩
    · have h : (c k).kind = .member := m k on
      rw [h]
      trivial
    · by_cases inside : e.scar k ∨ e.scar (k+1)
      · exact hit.seams k ok inside
      push Not at inside
      exact q.untouchedPair f ok inside.1 inside.2 time
  have ids := memberAddresses d (fun k on => j.registered (m k on))
  refine ⟨⟨d,fun k on => ?_⟩,rimPeriod d ids ?_,
    fun k on => ⟨(j.ground.letters _ (d.1 k on)).1,m k on⟩⟩
  · change (c k).addr.val % (j.s.Q:ℤ) = (k:ℤ)
    change k < j.s.Q at on
    rw [ids k on,Int.emod_eq_of_lt (by omega) (by omega)]
  · intro k on tip
    by_cases h : e.scar k
    · exact hit.tip k on h tip
    exact q.tipEarly f on tip h time
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
