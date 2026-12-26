module

public import Gacs.Paper.S21.Target
public import Gacs.Paper.S11.StartupRates

/-! Consumer B, both occurrences of
damage in §21.4. Query complete translated
restoration windows of the actual level.
The end of a time interval belongs to it. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Strong (Table Word Near Runs read line)
open Seven (Paths fair MarkedRule timeMark)

structure Trial (b : Bottom) (c : ℝ) where
  msg : Word 1
  η : ℝ
  pos : 0 < η
  small : η ≤ limit c b.plan
  ratio : ℝ
  ratio_pos : 0 < ratio
  ratio_le : ratio ≤ 1
  matrix : Seven.Wide.Noise (b.q+1)
  actual : Seven.Nearby b.tr matrix (ratio*η^2)
  μ : Measure (Paths (b.q+1))
  runs : Strong.Rectangles line matrix.table (b.init msg) matrix.rate μ

abbrev Sample (b : Bottom) := Paths (b.q+1)

variable {b : Bottom} {c : ℝ} (m : Trial b c)
instance prob : IsProbabilityMeasure m.μ := m.runs.1

def tile (f : Layout) (n : ℕ) (a : ℤ) (t : ℕ) (i : ℕ × ℕ) : Ten.Point :=
  (a + i.1 * (B f.R n:ℤ), -(t:ℝ) + i.2*(upper f.R n:ℝ))

def scars (b : Bottom) (n : ℕ) := Ten.startup (scales b.plan.large) b.tr n

def rectangle (b : Bottom) (n : ℕ) (a : ℤ) (t X Y : ℕ) : Set (Sample b) :=
  ⋃ i ∈ (Finset.range X ×ˢ Finset.range Y),
    Ten.hits (Eleven.size b.plan.large n) (scars b n) (tile b.plan n a t i)

/-- The analytic allowance η also bounds the true perturbation. All
existing coin estimates can continue to use that allowance. -/
theorem Trial.near : Seven.Nearby b.tr m.matrix m.η := by
  refine ⟨m.actual.1,m.actual.2.trans ?_⟩
  have one := m.small.trans (limit_bounds c b.plan).2.2.1
  exact (mul_le_of_le_one_left (sq_nonneg _) m.ratio_le).trans
    (by nlinarith [m.pos])

/-- Each startup test has a conditional certificate on its prescribed
support. Keep the ratio here for the three terminal noise charges. -/
theorem Trial.scaled (n : ℕ) :
    Ten.restores m.matrix (Eleven.size b.plan.large n) (scars b n)
      (ENNReal.ofReal (m.ratio * error b.plan.R m.η n)) := by
  have s := ((limit_bounds c b.plan).2.2.2 m.η m.small).1
  have h := (startupPrices b.plan.large b.tr m.pos s m.ratio_pos m.ratio_le m.actual n).2
  intro x
  exact Seven.monotone (h x) (Set.Subset.refl _) (Set.Subset.refl _)
    (ENNReal.ofReal_le_ofReal (half_le_self
      (mul_nonneg m.ratio_pos.le (positive b.plan.large m.pos n).1.le)))

/-- The larger §11 price is available on the identical support for
work, coin and growth estimates which do not need the ratio. -/
theorem Trial.restoration (n : ℕ) :
    Ten.restores m.matrix (Eleven.size b.plan.large n) (scars b n)
      (ENNReal.ofReal (error b.plan.R m.η n)) := by
  intro x
  exact Seven.monotone (m.scaled n x) (Set.Subset.refl _) (Set.Subset.refl _)
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
      (positive b.plan.large m.pos n).1.le m.ratio_le))

/-- A translated test on the actual path law spends only the scaled
price, including at an endpoint of the startup band. -/
theorem central (n : ℕ) (u : Ten.Point) :
    m.μ.real (Ten.hits (Eleven.size b.plan.large n) (scars b n) u) ≤
      m.ratio * error b.plan.R m.η n := by
  have obs := Ten.startup_obs (scales b.plan.large) b.tr n
  have h := Seven.conditional m.runs.2.2 (m.scaled n u)
    (obs.measurable u) (u := 0) (fun _ _ => zero_le) (H := Set.univ) (Or.inl rfl)
  apply ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg m.ratio_pos.le (positive b.plan.large m.pos n).1.le)
  simpa only [Set.univ_inter,measure_univ,one_mul] using h

/-- A box X body widths wide by Y
upper periods high costs XY times the
restoration rate. No disjoint support
assumption is needed for this union. -/
theorem rectangle_price (n : ℕ) (a : ℤ) (t X Y : ℕ) :
    m.μ.real (rectangle b n a t X Y) ≤ (↑(X*Y:ℕ):ℝ) * (m.ratio * error b.plan.R m.η n) := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  let I := Finset.range X ×ˢ Finset.range Y
  have eq : I.card = X*Y := by simp [I]
  rw [← eq,← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun _ _ => central m n _)

/-- Once the window count fits the
reserved budget the required loss in
the terminal calculation follows. -/
theorem pay_box (n : ℕ) (a : ℤ) (t X Y : ℕ) {E : Set (Sample b)}
    (h : E ⊆ rectangle b n a t X Y) (d : (↑(X*Y:ℕ):ℝ) ≤ toll b.plan n) :
    m.μ.real E ≤ m.ratio * loss b.plan m.η n := by
  unfold loss
  rw [mul_left_comm]
  exact (measureReal_mono h).trans ((rectangle_price m n a t X Y).trans
    (mul_le_mul_of_nonneg_right d (mul_nonneg m.ratio_pos.le
      (positive b.plan.large m.pos n).1.le)))

end
end Gacs.Paper.SelfOrg
