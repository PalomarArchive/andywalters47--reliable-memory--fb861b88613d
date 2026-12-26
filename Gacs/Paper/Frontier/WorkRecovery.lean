module

public import Gacs.Paper.Frontier.WorkIsland
public import Gacs.Paper.Frontier.Service
public import Gacs.Paper.Frontier.Landing
public import Gacs.Paper.Wide.Spacing
public import Gacs.Paper.S11.Charged

/-! §§17.2→19.5–7. For a real guarded task, choose two runs
beyond the last possible recovery time of each earlier direct
hit. Apply §17.2 there when supplied with the physical Purge
histories. Selection never assumes a vote or decoded result. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Task
open MeasureTheory Eleven Twelve Thirteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Task)

/-- The previous hit's charged period ends strictly before this read.
The physical schedule admits an attempt with no further first loss.
Its addressed row requires all four actual AfterPurge inputs. -/
def readyBy (a v : Time) :=
  expiry j.A a < v ∧
  ∀ W : Finset ℕ, W.card ≤ delta →
    ∃ n ≤ delta,
      unspent j.A e.x W (purged j.A a) (attempt j.A (purged j.A a) n)
        (attempt j.A (purged j.A a) (n+1)) ∧
      ∀ (k : Gap15.funded j.s) (r : Rims j.s),
        let start := attempt j.A a n
        AfterPurge j.A j.issuer j.portal (j.protocol k).signal e.x r start →
        addressed j.A e.x (sewnAt j.A start r) ∧ sewnAt j.A start r < v

theorem charges {a v : Time} (h : expiry j.A a < v) : e.readyBy a v := by
  refine ⟨h,?_⟩
  intro W size
  obtain ⟨n,l,u⟩ := find_attempt j.A e.x (purged j.A a) size
  refine ⟨n,l,u,?_⟩
  intro k r start b
  obtain ⟨row,dt⟩ := Seventeen.colony (j.protocol k) j.fills j.writesFace b
  refine ⟨row,lt_of_le_of_lt (dt.trans ?_) h⟩
  have bound : (n:Time) ≤ 21 := by exact_mod_cast (show n ≤ 21 from l)
  change a + (n:Time)*(95000*j.A.M.P.upper) + 100000*j.A.M.P.upper ≤
    a + 2095700*j.A.M.P.upper
  rw [add_assoc]
  apply add_le_add_right
  calc
    _ ≤ 21*(95000*j.A.M.P.upper)+100000*j.A.M.P.upper :=
      add_le_add_left (mul_le_mul_of_nonneg_right bound zero_le) _
    _ = 2095000*j.A.M.P.upper := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) zero_le

/-- The direct island belongs to this task. Aligned physical runs
are still required. In particular, no alignment or survival after
the recovered snapshot is inferred just from the clock budget. -/
structure Struck : Prop where
  hit : e.oneIsland
  reserve : ∀ a, expiry j.A a + j.s.low ≤ a + 2095850*j.s.low
  select : ∀ f, j.alignedRounds f → ∃ bad : Fin 3, ∀ i, i ≠ bad →
    ∀ v ∈ f i, ∀ a, smudge j.s j.L j.h e.x e.a a → a ≤ v → e.readyBy a v

theorem recover (h : e.oneIsland) : e.Struck := by
  refine ⟨h,?_,?_⟩
  · intro a
    change a + 2095700*j.s.high + j.s.low ≤ _
    rw [add_assoc]
    apply add_le_add_right
    change 2095700*(↑(upper j.s.plan.R j.s.n):Time) + ↑(lower j.s.plan.R j.s.n) ≤
      2095850 * ↑(lower j.s.plan.R j.s.n)
    exact_mod_cast j.s.plan.windows_cost j.s.n
  intro f ok
  obtain ⟨bad,spared⟩ := protected_votes ok e.openAt
  refine ⟨bad,?_⟩
  intro i good v hv a hit past
  apply e.charges
  by_contra! miss
  exact Set.disjoint_left.mp (spared i good) ⟨v,hv,past,miss⟩ hit

theorem workCases {P : Prop} (clear : e.clearWork → P) (wet : e.Struck → P) : P :=
  e.covered clear fun h => wet (e.recover h)

end
end Gacs.Paper.Frontier.Stage.Task
