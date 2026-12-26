module

public import Gacs.Paper.Gap15.ClockVoteBoundary

/-! G · §16.4 → §§19–20. The possible exceptions are located, rather than ruled out. With two sound reports at each unaffected column and no incorrect transfer across the exterior boundary, every wrong decision is in one interval of at most Δ sites. An adjacent split must meet the exceptional set. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

variable {panel : Panel j} {scar : ℕ → Prop}

variable (law : readsFrom j panel) (data : Outside j panel o a b d scar)
variable (closed : ¬leak j o a b scar d)
include law data closed

theorem wrong (on : k < j.s.Q) (bad : (stateRow j.r j.h o b k).doomed ≠ d) :
    scar k := by
  by_contra neg
  exact closed (breach law data on neg bad)

theorem exception :
    ∃ lo, ∀ k < j.s.Q, (stateRow j.r j.h o b k).doomed ≠ d →
      lo ≤ k ∧ k < lo + delta := by
  by_cases h : ∃ k, scar k
  · refine ⟨Nat.find h,fun k on bad => ?_⟩
    have hit := wrong law data closed on bad
    exact ⟨Nat.find_min' h hit,data.width (Nat.find_spec h) hit⟩
  exact ⟨0,fun k on bad => (h ⟨_,wrong law data closed on bad⟩).elim⟩

theorem touches (split : Doom.dissent j o b) :
    ∃ k, k+1 < j.s.Q ∧ (scar k ∨ scar (k+1)) ∧
      (stateRow j.r j.h o b k).doomed ≠ (stateRow j.r j.h o b (k+1)).doomed := by
  obtain ⟨k,on,bad⟩ := split
  refine ⟨k,on,or_iff_not_imp_left.mpr fun l => ?_,bad⟩
  exact wrong law data closed on fun eq =>
    bad (Eq.trans (by
      by_contra err
      exact l (wrong law data closed (Nat.lt_of_succ_lt on) err)) eq.symm)

end Ballot
end Stage

end
end Gacs.Paper.Frontier
