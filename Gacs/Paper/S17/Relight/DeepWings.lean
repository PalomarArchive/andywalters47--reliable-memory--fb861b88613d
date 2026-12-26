module

public import Gacs.Paper.S17.Relight.DeepPrice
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

/-! §17.2. Transport of the two genuine end margins to the intact wings. -/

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


/-- An intact segment extending all the way to a true tip
cannot have a late age. The cut case preserves the inward bound. -/
theorem wing_margin (f : funded j.s) (cover : e.contained r)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : e.exterior r a t) (on : k < j.s.Q)
    (side : (k < r.L ∧ k ≤ j.s.Q/2) ∨ (r.R ≤ k ∧ j.s.Q/2 ≤ k)) :
    (stateRow j.r j.h e.y t k).age.on ≤ j.s.U-2*j.s.Q := by
  let ws : ℕ → Cell j.s := stateRow j.r j.h e.y t
  have mark (k : ℕ) (g : flank (j:=j) r k) : (ws k).addr.val = k :=
    q.still_at f g.1 (q.standing_life cover g date seen)
  have near (k : ℕ) (on : k+1 < j.s.Q) (outside : k+1 < r.L ∨ r.R ≤ k) :
      siblings (ws k) (ws (k+1)) true :=
    q.live_joint f cover on outside date seen
  change (ws k).age.on ≤ _
  rcases side with ⟨left,lo⟩|⟨right,hi⟩
  · have lower (k : ℕ) (inset : k < r.L) (small : k ≤ j.s.Q/2)
        (pos : k < j.s.Q) : (ws k).age.on ≤ (ws 0).age.on + k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have close : Thirteen.ahead (ws (k+1)) (ws k) := by
          unfold Thirteen.ahead centerDist center
          rw [mark k ⟨by omega,.inl (by omega)⟩,mark (k+1) ⟨pos,.inl inset⟩,
            abs_eq_max_neg,abs_eq_max_neg]
          omega
        exact (inward_boundOn (near k pos (.inl inset)) close).trans
          (Nat.succ_le_succ (ih (by omega) (by omega) (by omega)))
    have tip : (ws 0).age.on + 4*j.s.Q < j.s.U :=
      q.tip_age f (.inl rfl) cover ⟨by omega,.inl (by omega)⟩ date short seen
    exact (lower k left lo on).trans (by omega)
  have upper (k : ℕ) (inset : r.R ≤ k) (large : j.s.Q/2 ≤ k)
      (pos : k < j.s.Q) : (ws k).age.on ≤ (ws (j.s.Q-1)).age.on+(j.s.Q-1-k) := by
    generalize eq : j.s.Q-1-k = n
    induction n generalizing k with
    | zero => rw [show k=j.s.Q-1 by omega];exact le_rfl
    | succ n ih =>
      have next : k+1 < j.s.Q := by omega
      have close : Thirteen.ahead (ws k) (ws (k+1)) := by
        unfold Thirteen.ahead centerDist center
        rw [mark k ⟨pos,.inr inset⟩,mark (k+1) ⟨next,.inr (by omega)⟩,
          abs_eq_max_neg,abs_eq_max_neg]
        omega
      exact (inward_boundOn (Thirteen.swap _ _ _ (near k next (.inr inset))) close).trans
        (Nat.succ_le_succ (ih (k+1) (by omega) (by omega) next (by omega)))
  have tip : (ws (j.s.Q-1)).age.on + 4*j.s.Q < j.s.U :=
    q.tip_age f (.inr (by omega)) cover ⟨by omega,.inr (by omega)⟩ date short seen
  exact (upper k right hi on).trans (by omega)

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
