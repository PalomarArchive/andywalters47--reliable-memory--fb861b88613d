module

public import Gacs.Paper.Frontier.DepositOutputGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Parity Live.Parity.Height
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.Task} {s : Level}

/-- When all Process runs are good there are no arbitrary banks.
One Boolean coordinate of the pulse is a unary function of the bit. -/
private theorem unary (f : Bool → Bool) (x : Fin 3 → Bool) :
    Gacs.Paper.majority (fun k => f (x k)) = f (Gacs.Paper.majority x) := by
  simp only [Gacs.Paper.majority]
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    cases h : f false <;> cases h' : f true <;> simp [h,h']

theorem chosenPulse (h : Six.Schedule (completed e).window)
    (X : Fin 3 → Parity.Trace) (coin : Bool)
    (paid : ∀ k, liveBank h k → Six.readJob j.s (X k))
    (correct : (∃ k, ¬liveBank h k) → ∀ k, liveBank h k →
      apart 4 (Six.saved j.s (picked g).degree (X k 0)) (Six.coded (picked g).scale coin)) :
    ∃ b, ∀ (f : Bool → Bool) (z : Fin 3 → Bool),
      (∀ k, liveBank h k → z k = f (Six.bit j.s (X k))) →
      Gacs.Paper.majority z = f b := by
  by_cases wet : ∃ k, ¬liveBank h k
  · obtain ⟨d,ok⟩ := Twenty.good_two j.r j.h e.openAt h.rounds
    refine ⟨coin,?_⟩
    intro f z issued
    refine Twenty.majority_correct _ d _ ?_
    intro k diff
    have dry : liveBank h k := by
      rintro ⟨u,smudge,hi,lo⟩
      exact Set.disjoint_left.mp (ok k diff) ⟨hi,lo⟩ smudge
    refine (issued k dry).trans (congrArg f ?_)
    exact (Six.readBack (s:=j.s) (picked g).scale ((picked g).headerWidth j.n) (paid k dry)).trans
      (Six.extracted _ _ (correct wet k dry))
  push Not at wet
  refine ⟨Gacs.Paper.majority (fun k => Six.bit j.s (X k)),?_⟩
  intro f z issued
  exact (congrArg Gacs.Paper.majority (funext fun k => issued k (wet k))).trans (unary _ _)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit

