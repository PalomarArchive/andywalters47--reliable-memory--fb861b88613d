module

public import Gacs.Paper.S07.Products

/-! §7.1, Definition 7.4. The output set and the designated subset
may both depend on the actual input triple. The maximum counts
an impossible question as contributing zero. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ}

abbrev SubsetMap (q : ℕ) := Triple q → Set (Word q)

structure Question (q : ℕ) where
  eligible : SubsetMap q
  desired : SubsetMap q
  sub : ∀ r, desired r ⊆ eligible r

def answer (A : Question q) (b : ℝ≥0∞) (r : Triple q) (s : Word q) : ℝ≥0∞ :=
  if s ∈ A.eligible r then if s ∈ A.desired r then 1 else 0 else b

def outlay (P : Noise q) (r : Triple q) (S : Set (Word q)) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (Strong.mass P.table r S.toFinset + P.rate))

/-- The questions the proof asks are settled by the first update in the
window: every answer is eligible. Only these have a price here. -/
def rateBound (P : Noise q) (A : Question q) (b : ℝ≥0∞) :=
  (∀ r, A.eligible r = Set.univ) ∧ ∀ r, outlay P r (A.desired r) ≤ b

/-- One letter in a given set costs its table mass plus the noise rate. -/
theorem letter_mean (P : Noise q) (z : ℤ → Triple q) (x : ℤ) (S : Set (Word q)) :
    upper P z (fun u : Draw q => if u x ∈ S then 1 else 0) ≤ outlay P (z x) S := by
  refine Wide.upper_le fun ν a => ?_
  have m : MeasurableSet {u : Draw q | u x ∈ S} :=
    (MeasurableSet.of_discrete (s := S)).preimage (measurable_pi_apply x)
  have e : (fun u : Draw q => if u x ∈ S then (1:ℝ≥0∞) else 0) =
      {u : Draw q | u x ∈ S}.indicator fun _ => 1 := by
    funext u
    simp [Set.indicator_apply]
  rw [e,lintegral_indicator_const m,one_mul]
  have t : {u : Draw q | u x ∈ S} = Wide.tile {x} (fun _ => S.toFinset) := by
    ext u
    simp [Wide.tile]
  rw [t]
  simpa [Wide.fee,outlay] using a {x} (fun _ => S.toFinset)

theorem answer_mean {P : Noise q} {A : Question q} {b : ℝ≥0∞} (h : rateBound P A b)
    (z : ℤ → Triple q) (x : ℤ) :
    upper P z (fun u : Draw q => answer A b (z x) (u x)) ≤ b := by
  simp only [answer,h.1,Set.mem_univ,ite_true]
  exact (letter_mean P z x _).trans (h.2 _)

end
end Gacs.Paper.Seven
