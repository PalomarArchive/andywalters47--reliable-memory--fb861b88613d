module

public import Gacs.Paper.S17.RowJoin
public import Gacs.Paper.S17.ClockMembers
public import Gacs.Paper.S17.Ridge
public import Gacs.Paper.S17.FenceAlarm

/-! The physical inputs of the color of a bidder. The row outside the opening keeps the one color it had before
the strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
set_option linter.concreteInstances false
variable [Gacs.Paper.Frontier.Shift]
variable {p : Design} {d : ℝ} {j : Stage p d}

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} {i k : ℕ} {a b v z w lo hi : Time} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- The color of the row before the strike. -/
theorem old_tone (on : k < j.s.Q) :
    (Seventeen.row j.A e.y a k).color = (Seventeen.row j.A e.y a 0).color := by
  have old := (q.land.base a ⟨le_rfl,le_self_add.trans q.land.near.le⟩).1.1.1.2
  induction k with
  | zero => rfl
  | succ k ih => exact (link_facts _ _ _ (old k on)).2.1.symm.trans (ih (by omega))

theorem rim_tone (cover : e.contained r) (seen : e.planted r a hi) (stop : hi ≤ e.v) (start : a ≤ lo) :
    Seventeen.rimHue j.A (e.opening r) e.y (Seventeen.row j.A e.y a 0).color lo hi := by
  intro x out w date live name
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have qq : (0:ℤ) < j.s.Q := by have := (stages j.s).1; omega
  let k := index (atCell j.A ⟨x,w⟩).toHead
  have k₀ : 0 ≤ k := Int.emod_nonneg _ qq.ne'
  have k₁ : k < j.s.Q := Int.emod_lt_of_pos _ qq
  have at₀ : x = Nineteen.place j.s e.y k.toNat := by
    change x-k*j.s.B = e.y at name
    change x = e.y+(k.toNat:ℤ)*j.s.B
    rw [Int.toNat_of_nonneg k₀]
    omega
  have fl : flank (j:=j) r k.toNat := by
    refine ⟨by omega,?_⟩
    by_contra! ins
    refine out ?_
    rw [at₀]
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast ins.1) pos.le) _,
      add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast ins.2) pos) _⟩
  have aw : a ≤ w := start.trans date.1
  have run := q.standing cover fl ⟨aw,date.2.trans stop⟩ (fun n g t h => seen n g t ⟨h.1,h.2.trans date.2⟩)
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite (Nineteen.place j.s e.y k.toNat)
    (Nineteen.place j.s e.y k.toNat) run.first
  have bit := j.earlier_bit g run j.retained (n:=g.n) le_rfl
  rw [g.last,←at₀] at bit
  refine bit.trans ?_
  rw [at₀]
  exact q.old_tone fl.1

end RecoveryWindow.Urgent
end
end Gacs.Paper.Frontier.Stage
