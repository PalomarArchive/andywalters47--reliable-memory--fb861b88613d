module

public import Gacs.Paper.S17.FinalNeed

/-! §17.2. A single real contact completes the whole sibling domain, including at a fractional date. -/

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
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


/-- An instantaneous reading on the two occupied faces of
the final seam is enough for every later observation. -/
theorem Divided.sealed {s : Time} (h : Divided j x r a t b k)
    (g : StripOn j x r s b) (f : funded j.s) (lips : mature j x r s b)
    (gap : r.L < r.R) (start : s ≤ a)
    (at₀ : a ≤ v) (met : joint j.A x v k)
    (later : v ≤ u) (stop : u ≤ b) :
    addressed j.A x u := by
  have pre := h.row _ ⟨at₀,later.trans stop⟩
  have all := h.row _ ⟨at₀.trans later,stop⟩
  refine ⟨⟨⟨?_,?_⟩,?_⟩,all⟩
  · intro n on
    have mem : (Seventeen.row j.A x u n).kind = .member := (all n on).1
    simp [mem,Kind.live]
  · intro n on
    by_cases same : n = k
    · subst n
      exact g.single_bond f lips gap h.left h.right (start.trans at₀)
        ⟨(pre k (Nat.lt_of_succ_lt h.space)).1,(pre _ h.space).1,met⟩ later stop
    exact h.linked u ⟨at₀.trans later,stop⟩ n on same
  intro n on
  have z : (Seventeen.row j.A x u n).addr.val = n := (all n on).2
  rw [Twelve.index,z,Int.emod_eq_of_lt (by omega) (by omega)]
end Chain
end Stage

end
end Gacs.Paper.Frontier
