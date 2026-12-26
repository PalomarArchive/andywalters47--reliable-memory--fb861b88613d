module

public import Gacs.Printed.S07.Budget
public import Mathlib.Probability.Independence.Integration

/-! §7.1 and §7.3. At a fixed history prefix, prices charged
in disjoint parts of a fresh row are independent. This proves
the product rule without assuming independence of entire windows. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} {P : Table q} {V W : Region} {b c : ℝ≥0∞} {F G : Process q}

def slice (V : Region) (n : ℕ) : Set ℤ := {x | (x,(n:Time)+1) ∈ V}

def projectDraw (V : Region) (n : ℕ) (u : Draw q) (x : slice V n) := u x.val

def fill (V : Region) (n : ℕ) (u : slice V n → Strong.MapLetter q) : Draw q :=
  fun x => if h : x ∈ slice V n then u ⟨x,h⟩ else default

/-- Extending a draw by arbitrary fixed values off a slice is measurable. -/
theorem fill_meas (V : Region) (n : ℕ) : Measurable (fill (q := q) V n) := by
  apply measurable_pi_iff.mpr
  intro x
  by_cases h : x ∈ slice V n
  · simp only [fill,dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [fill,dite_eq_right h]
    exact measurable_const

/-- The updated budget sees only the new draws within its slice. -/
theorem slice_eq (h : uses V F) (n : ℕ) (w : Paths q) (u : Draw q) :
    F (n+1) (replace n w (fill V n (projectDraw V n u))) =
      F (n+1) (replace n w u) := by
  refine h n _ _ (fun j t => (old _ _ t).trans (old _ _ t).symm) ?_
  intro x hx
  have l : x ∈ slice V n := hx
  rw [new,new]
  simp only [fill,dite_eq_left l,projectDraw]

/-- For each old history separately, the new values of two budgets
with disjoint supports are independent under the fresh draw law. -/
theorem budgets_independent (a : Budget P V b F) (d : Budget P W c G)
    (dis : Disjoint V W) (n : ℕ) (w : Paths q) :
    IndepFun (fun u => F (n+1) (replace n w u))
      (fun u => G (n+1) (replace n w u)) (source P) := by
  have ind : iIndepFun (fun i (u : Draw q) => u i) (source P) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => mapLaw P) (X := fun _ v => v)
      (fun _ => measurable_id)
  have sep : IndepFun (projectDraw V n) (projectDraw W n) (source P) :=
    ind.indepFun_set (slice V n) (slice W n)
      (Set.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp dis (show (x,(n:Time)+1) ∈ V from hx) hy)
      (fun _ => measurable_pi_apply _)
  have out := sep.comp (((a.meas (n+1)).comp (replace_meas n w)).comp (fill_meas V n))
    (((d.meas (n+1)).comp (replace_meas n w)).comp (fill_meas W n))
  simp only [Function.comp_def,slice_eq a.support,slice_eq d.support] at out
  exact out

/-- Two budgets on disjoint regions can be multiplied. The new price is the product of their initial prices. -/
theorem multiply (a : Budget P V b F) (d : Budget P W c G)
    (dis : Disjoint V W) : Budget P (V ∪ W) (b*c) (fun n w => F n w * G n w) := by
  refine ⟨fun n => (a.meas n).mul (d.meas n),fun w => by rw [a.initial,d.initial],?_,?_⟩
  · intro n w v oldRows sub
    dsimp only
    rw [a.support n w v oldRows (fun x hx => sub x (Or.inl hx)),
      d.support n w v oldRows (fun x hx => sub x (Or.inr hx))]
  · intro n w
    have e := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((a.meas (n+1)).comp (replace_meas n w)) ((d.meas (n+1)).comp (replace_meas n w))
      (budgets_independent a d dis n w)
    exact e.le.trans (mul_le_mul' (a.step _ _) (d.step _ _))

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
    have e := lintegral_add_left (μ := source P) ((a.meas (n+1)).comp (replace_meas n w))
      (fun u => G (n+1) (replace n w u))
    exact e.le.trans (add_le_add (a.step _ _) (d.step _ _))

/-- A constant reserve can be kept on any region, even the empty set. -/
theorem constant_budget (P : Table q) (V : Region) (b : ℝ≥0∞) :
    Budget P V b (fun _ _ => b) := by
  exact ⟨fun _ => measurable_const,fun _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ => by simp⟩

/-- A larger region can support any budget supported on a subset. -/
theorem widen (a : Budget P V b F) (h : V ⊆ W) : Budget P W b F :=
  ⟨a.meas,a.initial,fun n w v oldRows sub =>
    a.support n w v oldRows fun x hx => sub x (h hx),a.step⟩

end
end Gacs.Printed.Seven
