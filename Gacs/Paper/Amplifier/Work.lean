module

public import Gacs.Paper.Amplifier.Coin

/-! Consumer E, the exceptional lower
updates in the proof of Lemma 20.2(c).
Each selected work area is fixed before
the sample. Six body and period margins
on either side must fit inside W₀. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Seven (covers region)
variable {b : Bottom} {c : ℝ} (m : Trial b c) (n : ℕ) (x : ℤ) (a : Time)

structure Work (f : Layout) (n : ℕ) (x : ℤ) (a : Time) where
  locations : Finset Ten.Point
  count : locations.card ≤ 4 * Q f.R n * U f.R n
  inside : ∀ p ∈ locations, region (Ten.window (Eleven.size f.large n) p) ⊆
    region (future f (n+1) x a)

def hitWork (b : Bottom) (n : ℕ) (I : Finset Ten.Point) :=
  {w : Sample b | ∃ p ∈ I, w ∈ Ten.hits (Eleven.size b.plan.large n) (scars b n) p}

/-- Restoration on every prescribed
window is paid independently of any
simulation or starting restriction. -/
theorem actual_damage (p : Ten.Point) :
    covers m.matrix (region (Ten.window (Eleven.size b.plan.large n) p))
      (Ten.hits (Eleven.size b.plan.large n) (scars b n) p)
      (ENNReal.ofReal (error b.plan.R m.η n)) :=
  m.restoration n p

/-- The work-period charge pays
for all of these possible lower faults.
Their events and support may overlap. -/
theorem work_paid (g : Work b.plan n x a) :
    covers m.matrix (region (future b.plan (n+1) x a))
      (hitWork b n g.locations)
      (ENNReal.ofReal (workError b.plan.R m.η n)) := by
  refine Seven.monotone (Seven.sum (s := g.locations)
    (regions := fun p => region (Ten.window (Eleven.size b.plan.large n) p))
    (events := Ten.hits (Eleven.size b.plan.large n) (scars b n))
    (cost := fun _ => ENNReal.ofReal (error b.plan.R m.η n))
    (fun p _ => actual_damage m n p)) ?_ Set.Subset.rfl ?_
  · rintro _ ⟨i,k,p⟩
    exact g.inside i k p
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have p : (g.locations.card:ℝ) ≤ 4 * area b.plan.R n := by
    rw [area,← mul_assoc]
    exact_mod_cast g.count
  exact mul_le_mul_of_nonneg_right p (positive b.plan.large m.pos n).1.le

/-- The budget of one lower coin and
all the work faults is the next specified
coin price, including the exact factor 4. -/
theorem next_price : price m n + ENNReal.ofReal (workError b.plan.R m.η n) =
    price m (n+1) := by
  have p := (bias_tiny b.plan.large m.pos (below m) n).1
  rw [price,price,bias_step,← add_assoc,
    ENNReal.ofReal_add (by positivity) (positive b.plan.large m.pos n).2.1.le]

end
end Gacs.Paper.SelfOrg
