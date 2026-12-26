module

public import Gacs.Paper.S07.OneStep

/-! §7.1. Replace the next row by an arbitrary row of letters. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory
open Gacs.Strong (Word Path)
noncomputable section

variable {q : ℕ}

def replace (n : ℕ) (w : Paths q) (u : Draw q) : Paths q := Wide.put n w u

def determined {X : Type} (n : ℕ) (F : Paths q → X) :=
  ∀ w v, (∀ j ≤ n, w j = v j) → F w = F v

theorem replace_meas (n : ℕ) (w : Paths q) : Measurable (replace n w) :=
  (Wide.put_meas n).comp measurable_prodMk_left

/-- Every previously observed row stays exactly fixed. -/
theorem old {n j : ℕ} (w : Paths q) (u : Draw q) (hj : j ≤ n) : replace n w u j = w j :=
  Wide.put_old w u hj

/-- The next letter at a site is the supplied one. -/
theorem new (n : ℕ) (w : Paths q) (u : Draw q) (x : ℤ) : replace n w u (n+1) x = u x :=
  congrFun (Wide.put_new n w u) x

end
end Gacs.Paper.Seven
