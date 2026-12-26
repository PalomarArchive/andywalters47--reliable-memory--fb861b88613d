module

public import Gacs.Paper.Lift21.Room

/-! C ← 21.11. The pathwise size calculation, (21.12)–(21.17), used by the stopped coin price for one fixed destination interval. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {N : ℕ} (L : Fin (N+1) → ℕ)
def grows (i : Fin N) := 5 * L i.castSucc ≤ 4 * L i.succ
def gains := Finset.univ.filter (grows L)

/-- The exact 5/4 threshold of (14.5) telescopes over any path
of positive nondecreasing sizes. No restriction on the times at
which the gains occur is needed. -/
theorem expansion (pos : ∀ i, 0 < L i) (weak : ∀ i : Fin N, L i.castSucc ≤ L i.succ) :
    (5/4:ℝ)^(gains L).card ≤ L (Fin.last N) := by
  let r : Fin (N+1) → ℝ := fun i => L i
  let a (i : Fin N) : ℝ := if grows L i then 5/4 else 1
  have p (i) : 0 < r i := Nat.cast_pos.mpr (pos i)
  have s (i : Fin N) : r i.castSucc * a i ≤ r i.succ := by
    unfold a
    split
    · rename_i e
      have d : 5*r i.castSucc ≤ 4*r i.succ := by
        unfold r
        exact_mod_cast (show 5 * L i.castSucc ≤ 4 * L i.succ from e)
      linarith
    · rw [mul_one]
      exact Nat.cast_le.mpr (weak i)
  have v : ∏ i, a i = (5/4:ℝ)^(gains L).card := by
    unfold gains a
    rw [← Finset.prod_const, Finset.prod_filter]
  have b : (∏ i : Fin N, r i.castSucc) * (∏ i, a i) ≤ ∏ i : Fin N, r i.succ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (p _).le
      (by unfold a; split <;> norm_num)) (fun i _ => s i)
  have eq := (Fin.prod_univ_succ r).symm.trans (Fin.prod_univ_castSucc r)
  rw [← v]
  apply le_of_mul_le_mul_left _ (Finset.prod_pos (s := Finset.univ)
    (f := fun i : Fin N => r i.castSucc) (fun i _ => p _))
  exact b.trans ((le_mul_of_one_le_left (Finset.prod_pos (fun i _ => p _)).le
    (show 1 ≤ r 0 by unfold r; exact_mod_cast pos 0)).trans_eq eq)

variable (f : Layout) (n : ℕ) (c : ℝ)

def allowance := ⌊(rate c f + 1) * ((↑(n+1:ℕ):ℝ)+1)⌋₊
def portion := Adaptive.theta (rate c f + 1) (n+1)

/-- The maximal size 5Q and the lower growth ratio bound the
number of large steps by an integer independent of the history. -/
theorem few (hc : 1 < c) (pos : ∀ i, 0 < L i)
    (weak : ∀ i : Fin N, L i.castSucc ≤ L i.succ)
    (cap : L (Fin.last N) ≤ 5*Q f.R n) :
    (gains L).card ≤ allowance f n c := by
  have r : (5:ℝ) ≤ f.R := by exact_mod_cast (le_trans (by decide : 5 ≤ 23) f.large)
  apply Nat.le_floor
  refine Adaptive.growth_budget (k := n+1) r (by linarith [(rate_bounds c f hc).2.2]) ?_
  exact (expansion L pos weak).trans (by unfold Q at cap; exact_mod_cast cap)

/-- The price for a fixed translate includes every possible
sequence of stall locations and every interruption. -/
theorem rounds_cost (hc : 1 < c) (h : speed * rate c f ≤ (f.a:ℝ)^2) :
    (2:ℝ)^allowance f n c * (63/64)^rounds f n ≤ portion f n c := by
  have z : 0 ≤ rate c f + 1 := by linarith [(rate_bounds c f hc).2.1]
  exact Adaptive.enough_trials z (Nat.succ_pos n)
    (Nat.floor_le (by positivity)) (plentiful f n c hc h)

end
end Gacs.Paper.Lift21
