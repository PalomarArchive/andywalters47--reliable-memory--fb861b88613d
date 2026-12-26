module

public import Gacs.Paper.Frontier.HueGoal
public import Gacs.Paper.Time19.Child

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000

variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {k : ℕ}

/-- A real order requires a completed computation part of a stage.
A nonzero size already costs more than the entire early interval. -/
theorem noOrder (big : 2*SelfOrg.cost ≤ s.plan.R) (small : k ≤ 3000)
    (old : Quiet i.center.2 k) (r : Bool) : ¬germWants i.center.2.sprout r := by
  intro w
  have g : i.center.2.kind = .germ := w.1
  have live : i.center.2.kind.live := by rw [g];decide
  have young := (old live).2.2.1
  have d := w.2.2.2.2.2.2.2.2.1
  have pos : 1 ≤ i.center.2.core.val.size.val := by
    have a := (abs_nonneg _).trans_lt d
    exact Nat.one_le_iff_ne_zero.mpr (fun e => by
      change (0:ℤ) < (i.center.2.core.val.size.val:ℤ) at a
      simp [e] at a)
  have start : i.center.2.core.val.stageStart.val +
      s.plan.R*i.center.2.core.val.size.val/10 ≤ i.center.2.core.val.age.val := w.2.1.1
  have := Nat.le_mul_of_pos_right s.plan.R pos
  norm_num [SelfOrg.cost] at big
  omega

theorem silence (big : 2*SelfOrg.cost ≤ s.plan.R) (small : k ≤ 3000)
    (old : Quiet i.center.2 k) (on : i.center.2.kind ≠ .vac)
    (step : Follows i z) (alive : z.kind.live) (b : Bool) : z.repair.wish b = .latent := by
  have base : i.center.2.kind = .germ ∨ i.center.2.kind = .latent :=
    or_iff_not_imp_right.mpr fun h => (old ⟨on,h⟩).1
  obtain ⟨x,rfl⟩ := step.on alive.1
  rw [put_repair]
  simp only [D.repair,D.actor]
  split
  · rfl
  exact (Time19.Chase.Series.localWish base b).trans (ite_eq_right (noOrder big small old b))

end FirstHue

end
end Gacs.Paper.Frontier
