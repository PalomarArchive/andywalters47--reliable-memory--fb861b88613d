module

public import Gacs.Paper.Gap15.RimWindow

/-! §13.6 → §20.2. In a cohort a pitch at the Compute threshold cannot have a split anywhere in its Q-pitch row. The bound is bidirectional, even though the row is initially only a cohort. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

namespace WindowCost
open FinishSpan
variable {j : Stage p e}
namespace LiveWindow
variable (h : LiveWindow j o a b t k)

theorem radial {s : Level} {f : ℕ → Cell s} {i : ℕ} (row : Thirteen.full f)
    (early : 2*s.Q < s.compute)
    (on : i < s.Q) (cut : (f i).age.val = s.compute)
    (n : ℕ) (small : n ≤ s.Q) (k : ℕ) (limit : k < s.Q) (left : i ≤ k+n) (right : k ≤ i+n) :
    s.compute ≤ (f k).age.val + n ∧ (f k).age.val ≤ s.compute+n := by
  have endAt : s.compute+4*s.Q ≤ s.U :=
    add_le_add (le_self_add.trans (le_self_add.trans le_self_add) : s.compute ≤ s.stop) le_rfl
  have q := (stages s).1
  induction n generalizing k with
  | zero =>
    have eq : k = i := by omega
    rw [eq,cut]
    omega
  | succ n step =>
    rcases lt_trichotomy k i with l|e|l
    · have m := (row.1.2 k (by omega)).2.2.1
      have prev := step (by omega) (k+1) (by omega) (by omega) (by omega)
      rcases m with same|split
      · have r := same.1
        unfold common Thirteen.layer at r
        omega
      have r := split.crossing
      unfold straddle cutPair at r
      omega
    · rw [e,cut];omega
    cases k with
    | zero => omega
    | succ k =>
      have m := (row.1.2 k limit).2.2.1
      have prev := step (by omega) k (by omega) (by omega) (by omega)
      rcases m with same|split
      · have r := same.1
        unfold common Thirteen.layer at r
        omega
      have r := split.crossing
      unfold straddle cutPair at r
      omega

end LiveWindow
end WindowCost

end Stage

end
end Gacs.Paper.Frontier

