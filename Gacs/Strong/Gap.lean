module

public import Gacs.Strong.Redraw
public import Mathlib.Tactic.NormNum

/-! The quantitative retention assertion implies genuine late-time
separation of distinct messages. In particular it rules out convergence
from all constant configurations to a common single-site marginal. -/

@[expose] public section

namespace Gacs.Strong
open MeasureTheory
noncomputable section

variable {X : Type} {q d : ℕ} {v : View X} {P : Table q} {F : Field q d}
  {c : ℝ}

def event (F : Field q d) (s : Word d) (n : ℕ) (x : X) : Set (Path X q) :=
  {w | read F (w n x) = s}

/-- The prescribed readout is a measurable local observable. -/
theorem event_meas (F : Field q d) (s : Word d) (n : ℕ) (x : X) :
    MeasurableSet (event F s n x) :=
  (read_point n x) (MeasurableSet.of_discrete (s := {a | read F a = s}))

/-- Every field in the reviewed statement contains a genuine bit.
The existence of its first position implies positive alphabet width. -/
theorem genuine (F : Field q d) :
    0 < q ∧ ∃ s t : Word d, s ≠ t :=
  let i : Fin d := ⟨0,F.nonempty⟩
  ⟨Nat.zero_lt_of_lt (F.pos i).isLt,fun _ => false, fun _ => true,
    fun h => Bool.false_ne_true (congrFun h i)⟩

/-- Distinct readouts cannot arise from the same starting word. -/
theorem distinct {a b : Word q} {s t : Word d} (h : s ≠ t) (ha : read F a = s)
    (hb : read F b = t) : a ≠ b :=
  fun e => h (ha.symm.trans ((congrArg (read F) e).trans hb))

/-- From time eight on the power-law transient is at most one eighth. -/
theorem transient (hc : 1 < c) (n : ℕ) (hn : 8 ≤ n) :
    (n : ℝ) ^ (-c) ≤ 1 / 8 := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ n)
    (neg_le_neg hc.le)).trans ?_
  rw [Real.rpow_neg_one, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hn'

/-- Two accurate laws yield a gap strictly exceeding one half in the
same recorded event as soon as the two error terms are each ≤ 1/8. -/
theorem pair_gap {C ε : ℝ} {μ ν : Measure (Path X q)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s t : Word d} (hne : s ≠ t) (hc : 1 < c)
    (small : C*ε ≤ 1/8) (a : Accurate F s c C ε μ) (b : Accurate F t c C ε ν)
    (x : X) (n : ℕ) (hn : 8 ≤ n) :
    1/2 < μ.real (event F s n x) - ν.real (event F s n x) := by
  have comp := probReal_compl_eq_one_sub (μ := μ) (event_meas F s n x)
  have sub : event F s n x ⊆ {w | read F (w n x) ≠ t} := by
    intro w hw eq
    exact hne (hw.symm.trans eq)
  have bad := (measureReal_mono sub).trans_lt (b x n (by omega))
  have first : μ.real (event F s n x)ᶜ < (n:ℝ)^(-c) + C * ε := a x n (by omega)
  linarith [transient hc n hn]

/-- A single choice of starts and positive threshold separates every
pair of messages at all sites, from time eight onward, for every nearby
table and every choice of its path laws. -/
theorem separation (hc : 1 < c) (h : Remembers v P F c) :
    ∃ (init : Word d → Word q) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
    (∀ s, read F (init s) = s) ∧
    ∀ ε, 0 < ε → ε ≤ δ → ∀ Q, Near P Q ε → ∀ s t, s ≠ t →
    ∀ μ ν, Runs v Q (init s) μ → Runs v Q (init t) ν →
    ∀ x n, 8 ≤ n → 1/2 < μ.real (event F s n x) - ν.real (event F s n x) := by
  obtain ⟨C,δ,hC,hδ,h1,h⟩ := h
  choose init start acc using h
  refine ⟨init,min δ ((1/8)/C),lt_min hδ (div_pos (by norm_num) hC),
    (min_le_left _ _).trans h1,start,?_⟩
  intro ε he hs Q hn s t ne μ ν r u x n ht
  let : IsProbabilityMeasure μ := r.1
  let : IsProbabilityMeasure ν := u.1
  obtain ⟨hδ',hC'⟩ := le_min_iff.mp hs
  have small : C * ε ≤ 1/8 := by rw [mul_comm]; exact (le_div_iff₀ hC).mp hC'
  exact pair_gap ne hc small ((acc s ε he hδ' Q hn).2 μ r)
    ((acc t ε he hδ' Q hn).2 ν u) x n ht

/-- In particular any successful memory on a countable lattice
furnishes one strictly positive fixed PCA and two distinct homogeneous
starts whose projected marginals remain separated at every late date. -/
theorem positive_rates [Countable X] (hc : 1 < c) (h : Remembers v P F c) :
    ∃ (Q : Table q) (a b : Word q) (μ ν : Measure (Path X q)), Positive Q ∧ a ≠ b ∧
    Runs v Q a μ ∧ Runs v Q b ν ∧ ∀ x n, 8 ≤ n →
    1/2 < μ.real (event F (read F a) n x) - ν.real (event F (read F a) n x) := by
  obtain ⟨init,δ,hδ,h1,start,sep⟩ := separation hc h
  obtain ⟨s,t,ne⟩ := (genuine F).2
  let p : Rate := ⟨δ,hδ.le,h1⟩
  let Q := mixture P (uniform q) p
  obtain ⟨μ,r⟩ := runs_exists v Q (init s)
  obtain ⟨ν,u⟩ := runs_exists v Q (init t)
  refine ⟨Q,init s,init t,μ,ν,mixed_positive _ _ _ hδ (uniform_positive _),
    distinct ne (start _) (start _),r,u,?_⟩
  rw [start s]
  exact sep δ hδ le_rfl Q (mixed_near _ _ p) s t ne μ ν r u

end
end Gacs.Strong
