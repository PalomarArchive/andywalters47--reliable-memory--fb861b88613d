module

public import Gacs.Paper.S17.PatchRow

/-! §16.4. The active column leaves a nonterminal margin on each protected pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- Each step away from the monitored clock costs at most
one ordinary age. This argument needs no clock alignment
beyond the checked common-period links in the interval. -/
theorem Strip.growth (q : j.Strip x i m t) (on : around i m k) :
    (stateRow j.r j.h x t k).age.val ≤ (stateRow j.r j.h x t i).age.val + m := by
  induction m generalizing k with
  | zero =>
    have eq : k = i := by unfold around at on;omega
    subst k
    exact le_rfl
  | succ m ih =>
    have smaller := q.shrink (Nat.le_succ m)
    rcases lt_trichotomy k i with l|e|l
    · have inset : around i m (k+1) := by unfold around at *;omega
      have a := ih smaller inset
      have b := q.pair _ on (inset.weaken (Nat.le_succ _))
      unfold common Thirteen.layer at b
      omega
    · rw [e];omega
    cases k with
    | zero => omega
    | succ k =>
      have inset : around i m k := by unfold around at *;omega
      have a := ih smaller inset
      have b := q.pair _ (inset.weaken (Nat.le_succ _)) on
      unfold common Thirteen.layer at b
      omega

/-- Even one additional authorized move cannot reach the
terminal age at a protected interior site. -/
theorem Strip.before (q : j.Strip x i m t) (z : inside j.s i m) (on : around i m k)
    (early : j.belowAt x i t) :
    (stateRow j.r j.h x t k).age.val + 1 < j.s.U - 1 := by
  have a := q.growth on
  unfold inside at z
  unfold belowAt at early
  omega

/-- On the smaller interval both real neighbors are
available to the writer at every pitch. -/
theorem Strip.sides (q : j.Strip x i (m+1) t) (z : inside j.s i (m+1))
    (on : around i m k) (r : Bool) :
    let y := Nineteen.place j.s x k
    member j.A (near j.A y r) t ∧ Gap15.neighborsAt j.A y r t ∧
      common (j.A.F (j.h y t)).toCell (j.A.F (j.h (near j.A y r) t)).toCell := by
  dsimp only
  have here := on.weaken (Nat.le_succ _)
  have spare := around.inner z here
  unfold Gap15.neighborsAt
  cases r
  · cases k with
    | zero => omega
    | succ k =>
      have left : around i (m+1) k := by unfold around at *;omega
      rw [(j.pitch_next x k).2]
      exact ⟨q.life k left,Thirteen.swap _ _ _ (q.edge k left here),
        or_comm.mp (q.pair k left here)⟩
  have right : around i (m+1) (k+1) := by unfold around at *;omega
  rw [(j.pitch_next x k).1]
  exact ⟨q.life _ right,q.edge _ here right,q.pair _ here right⟩

end Stage

end
end Gacs.Paper.Frontier
