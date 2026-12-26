module

public import Gacs.Paper.S07.Budget
public import Mathlib.Probability.Independence.Integration

/-! §7.1 and §7.3. At a fixed history prefix, prices charged
in disjoint parts of a fresh row are independent. This proves
the product rule without assuming independence of entire windows. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} {P : Noise q} {V W : Region} {b c : ℝ≥0∞} {F G : Process q}

def slice (V : Region) (n : ℕ) : Set ℤ := {x | (x,(n:Time)+1) ∈ V}

/-- A budget on V reads only the letters of the next row that lie in V. -/
theorem budget_reads (a : Budget P V b F) (n : ℕ) (w : Paths q) :
    Wide.reads (slice V n) (fun u => F (n+1) (replace n w u)) := by
  intro u v e
  refine a.support n _ _ (fun j t => (old _ _ t).trans (old _ _ t).symm) ?_
  intro x hx
  rw [new,new,e x hx]

theorem slices {V W : Region} (dis : Disjoint V W) (n : ℕ) : Disjoint (slice V n) (slice W n) :=
  Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp dis (show (x,(n:Time)+1) ∈ V from hx) hy

/-- Two budgets on disjoint regions can be multiplied. The new price is the product of their initial prices. -/
theorem multiply (a : Budget P V b F) (d : Budget P W c G)
    (dis : Disjoint V W) : Budget P (V ∪ W) (b*c) (fun n w => F n w * G n w) := by
  refine ⟨fun n => (a.meas n).mul (d.meas n),fun w => by rw [a.initial,d.initial],?_,?_⟩
  · intro n w v oldRows sub
    dsimp only
    rw [a.support n w v oldRows (fun x hx => sub x (Or.inl hx)),
      d.support n w v oldRows (fun x hx => sub x (Or.inr hx))]
  · intro n w
    exact (Wide.upper_mul ((a.meas (n+1)).comp (replace_meas n w))
      ((d.meas (n+1)).comp (replace_meas n w)) (budget_reads a n w) (budget_reads d n w)
      (slices dis n)).trans (mul_le_mul' (a.step _ _) (d.step _ _))

/-- Adding two budgets is always legitimate. Both may inspect the
same draws because the inequality for a sum uses linearity. -/
theorem combine (a : Budget P V b F) (d : Budget P W c G) :
    Budget P (V ∪ W) (b+c) (fun n w => F n w + G n w) := by
  refine ⟨fun n => (a.meas n).add (d.meas n),fun w => by rw [a.initial,d.initial],?_,?_⟩
  · intro n w v oldRows sub
    dsimp only
    rw [a.support n w v oldRows (fun x hx => sub x (Or.inl hx)),
      d.support n w v oldRows (fun x hx => sub x (Or.inr hx))]
  · intro n w
    exact (Wide.upper_add ((a.meas (n+1)).comp (replace_meas n w))).trans
      (add_le_add (a.step _ _) (d.step _ _))

/-- A constant reserve can be kept on any region, even the empty set. -/
theorem constant_budget (P : Noise q) (V : Region) (b : ℝ≥0∞) :
    Budget P V b (fun _ _ => b) := by
  exact ⟨fun _ => measurable_const,fun _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ => (Wide.upper_const _ _ _).le⟩

/-- A larger region can support any budget supported on a subset. -/
theorem widen (a : Budget P V b F) (h : V ⊆ W) : Budget P W b F :=
  ⟨a.meas,a.initial,fun n w v oldRows sub =>
    a.support n w v oldRows fun x hx => sub x (h hx),a.step⟩

end
end Gacs.Paper.Seven
