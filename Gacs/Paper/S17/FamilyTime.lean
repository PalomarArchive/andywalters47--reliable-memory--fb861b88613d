module

public import Gacs.Paper.S17.FamilyExpiry

/-! G → F. Use outer measure to price all missing dates before the last surviving ancestral class, allowing intermittent and simultaneous changes. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- A possibly nonmeasurable set of dates with a bound on
every pairwise difference fits in one closed interval of
that length, without doubling the charge. -/
theorem priceDiameter (E : Set ℝ) (d : Time)
    (span : ∀ z ∈ E, ∀ x ∈ E, x ≤ z+d) :
    volume E ≤ ENNReal.ofReal d := by
  rcases E.eq_empty_or_nonempty with h|⟨z,e⟩
  · simp [h]
  have bounded : BddBelow E := ⟨z-d,fun x k => by linarith only [span x k z e]⟩
  have fit : E ⊆ Set.Icc (sInf E) (sInf E+d) := by
    intro x h
    refine ⟨csInf_le bounded h,?_⟩
    rw [← sub_le_iff_le_add]
    exact le_csInf ⟨z,e⟩ (fun y k => sub_le_iff_le_add.mpr (span y k x h))
  refine (measure_mono fit).trans ?_
  rw [Real.volume_Icc,add_sub_cancel_left]

/-- Every missed observation in this set still has some
root strictly below q somewhere later in the window. -/
def beforeExtinction (p : Gap15.Fields A) (r : Rim) (o : ℤ) (a b : Time) (q : ℕ) :
    Set ℝ := {z | z ∈ misses A o (r.place 0) (beginRim s a) b ∧
      ¬gone p r o a b z.toNNReal q}

/-- Earliest classes strictly below q have already disappeared,
and the marking deadline for q itself has passed. -/
def afterCharge (p : Gap15.Fields A) (r : Rim) (o : ℤ) (a b : Time) (q : ℕ) (z : ℝ) :=
  ∃ u, beginRim s a ≤ u ∧ gone p r o a b u q ∧ u+markTime s (q+1) ≤ z.toNNReal

/-- Cumulative charge for the first n root classes. -/
def familyPrice (n : ℕ) : ℕ := n*(n+1)*1604000

theorem nextPrice (s : Level) (n : ℕ) :
    (familyPrice n:ℝ)*s.high + markTime s (n+1) + killTime s n ≤
      (familyPrice (n+1):ℝ)*s.high := by
  have l : familyPrice n + (n+1)*3200010 + n*6000 ≤ familyPrice (n+1) := by
    rw [show familyPrice (n+1) = familyPrice n + (n+1)*3208000 by unfold familyPrice; ring]
    omega
  unfold markTime killTime
  push_cast
  rw [←mul_assoc,←mul_assoc (n:ℝ),←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)

/-- The real held dates are nonnegative and their coercions
back to physical times stay in the inspected subinterval. -/
theorem missedTime {z : ℝ} (h : z ∈ misses A o y a b) :
    0 ≤ z ∧ a < z.toNNReal ∧ z.toNNReal ≤ b := by
  have x : 0 ≤ z := a.coe_nonneg.trans h.1.1.le
  refine ⟨x,?_,?_⟩
  · rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ x]
    exact h.1.1
  rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ x]
  exact h.1.2

/-- The initial waiting part of a root's charge cannot
extend more than one marker interval past any earlier date
in the same part. -/
theorem firstPortion (p : Gap15.Fields A) (r : Rim) (o : ℤ) (a b : Time) (q : ℕ) :
    volume {z | z ∈ beforeExtinction p r o a b (q+1) ∧
        gone p r o a b z.toNNReal q ∧ ¬afterCharge p r o a b q z} ≤
      ENNReal.ofReal (markTime s (q+1)) := by
  apply priceDiameter
  rintro w ⟨⟨dw,_⟩,g,_⟩ z ⟨⟨dz,_⟩,_,early⟩
  obtain ⟨p₀,k,_⟩ := missedTime dw
  by_contra! h
  apply early
  refine ⟨w.toNNReal,k.le,g,?_⟩
  rw [←NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ p₀]
  exact h.le.trans (Real.le_coe_toNNReal z)

end
end Gacs.Paper.Seventeen.Locus
