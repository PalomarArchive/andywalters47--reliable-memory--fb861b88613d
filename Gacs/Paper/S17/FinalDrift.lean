module

public import Gacs.Paper.S17.FinalDuel

/-! §17.2. Compare the two actual tip ages via the last undamaged row. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

open Chain
/-- On a disagreement between the grant fronts the last
intact snapshot bounds the discrepancy on ordinary ages.
The two lips can each drift by at most 150002 calls and
the matched paths cost at most their actual lengths. -/
theorem disputed_age {u w z : Time}
    (shape : e.Rising r v b) (seen : e.planted r a z)
    (stop : z ≤ e.v) (short : z ≤ b+100000*j.s.high)
    (div : Divided j e.y r t u z k) (after : b ≤ t) (date : w ∈ Set.Icc t z)
    (low : ∀ n < j.s.Q, (plate j e.y w n).age.on < j.s.U-1) :
    (plate j e.y w k).age.on ≤ (plate j e.y w (k+1)).age.on+300100 ∧
    (plate j e.y w (k+1)).age.on ≤ (plate j e.y w k).age.on+300100 := by
  have L := shape.L
  have R := shape.R
  have p := div.left
  have l := div.right
  have span := r.middle (by omega) (by omega)
  unfold delta at span
  have date' := show w ∈ Set.Icc b z from ⟨after.trans date.1,date.2⟩
  have m₀ := q.lip_shift shape seen stop short date' (k:=r.L-1) (by unfold flank; omega)
  have m₁ := q.lip_shift shape seen stop short date' (k:=r.R) (by unfold flank; omega)
  have fl := row_span (j:=j) (f:=plate j e.y w) (m:=r.L-1) (n:=k) (by omega)
    (fun n _ h => low n (by omega)) (fun n _ h => div.linked _ date n (by omega) (by omega))
  have fr := row_span (j:=j) (f:=plate j e.y w) (m:=k+1) (n:=r.R) l
    (fun n _ h => low n (by omega)) (fun n h _ => div.linked _ date n (by omega) (by omega))
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  have initial (n) (h : n < j.s.Q) : (plate j e.y b n).age.on < j.s.U-1 := by
    have s : (plate j e.y b n).age.on+5*j.s.Q < j.s.U := q.initial_age ⟨ab,le_rfl⟩ h
    omega
  have old := row_span (j:=j) (f:=plate j e.y b) (m:=r.L-1) (n:=r.R) (by omega)
    (fun n _ h => initial n (by omega))
    (fun n _ h => (q.land.base b ⟨ab,le_rfl⟩).1.1.1.2 n (by change n+1 < j.s.Q; omega))
  omega
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
