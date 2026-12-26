module

public import Gacs.Paper.S17.LeadWalk
public import Gacs.Paper.S17.Collision

/-! G → §16.1. Price the old-stock walk against the same four-percent search, the 266-period Purge interval and the actual old-side age bill. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- Each older lateral step plus all intervening switches
cost at most 402 more age units. The full walk fits the
reserve used to exclude a recent animation. -/
theorem enough_age {n : ℕ} (g : 25*n ≤ s.Q) :
    15000000*s.Q + 402*n ≤ Gap15.lossJ s := by
  unfold Gap15.lossJ Gap15.budgetJ
  rw [show Gap15.attribUnits = 846302829 by decide]
  omega

/-- Eleven Q upper dwells pay for a full four-percent
walk, including all skipped non-switch periods. -/
theorem old_price {n : ℕ} (g : 25*n ≤ s.Q) :
    Locus.lag s n ≤ spanCost s 11 := by
  unfold Locus.lag spanCost
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (by omega : n*266 ≤ 11*s.Q)

/-- Every chosen observation in the shared interval accepts
the complete prior walk, without inspecting before the opening. -/
theorem time_for_old {w : ℝ} (inK : w ∈ dates s a) :
    a+s.high+spanCost s 11 < w.toNNReal := by
  have hk : (a:ℝ)+spanCost s 3200000 < w := inK.1
  have pos : 0 ≤ w := (by positivity : 0 ≤ (a:ℝ)+spanCost s 3200000).trans hk.le
  have lim : s.high+spanCost s 11 ≤ spanCost s 3200000 := by
    unfold spanCost
    rw [←one_add_mul]
    apply mul_le_mul_of_nonneg_right _ zero_le
    have n := reach_modulus s
    exact_mod_cast (by omega : 1+11*s.Q ≤ 3200000*s.Q)
  rw [add_assoc]
  refine lt_of_le_of_lt (add_le_add_right lim _) ?_
  rwa [←NNReal.coe_lt_coe,NNReal.coe_add,Real.coe_toNNReal _ pos]

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)
variable {o : ℤ} {m i k : ℕ} {w : Event}

/-- All actual nonmember exceptions reach their own first
observed conversion as old stock, at a genuine high age. -/
theorem mature_precursor (f : Gap15.funded j.s)
    (g : Search j.s j.L j.h y a b)
    (first : a+j.s.high < t)
    (chain : Precursory j.A a o y t b m w k)
    (old : (atCell j.A ⟨w.x,t⟩).kind ≠ .member) :
    Mature (atCell j.A ⟨w.x,t⟩) (15000000*j.s.Q) ∧
      beforeFinish (atCell j.A ⟨w.x,t⟩) := by
  have near := inspect chain.near chain.reached.reach
  have col := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground g.dry g.old g.span w.x near
  have seen := j.see g near (le_self_add.trans first.le)
    (chain.alive.1.trans chain.reached.ordered)
  obtain ⟨life⟩ := chain.alive.history col first chain.reached.ordered seen g.span
  have done := chain.alive.2.1.2
  refine ⟨⟨chain.alive.2.2 t ⟨le_rfl,chain.alive.1⟩,old,?_⟩,
    life.prior_role (j.protocol f).table old done⟩
  exact (life.old (j.protocol f).table old done).trans (Nat.add_le_add_left life.charges _)

end Stage

end
end Gacs.Paper.Frontier
