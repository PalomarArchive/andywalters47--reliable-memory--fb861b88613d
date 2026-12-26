module

public import Gacs.Adaptive.Schedule

/-! Finite-horizon adaptive probability estimates inside a run on an
infinite lattice. The local one-letter inequality suffices for a bound
conditional on every admissible root event, without conditioning on any
later choice. -/

@[expose] public section

namespace Gacs.Adaptive
open Strong MeasureTheory
noncomputable section

variable {X : Type} {q N : ℕ} {μ : Measure (Path X q)} {P : Table q}
  {v : View X} {a : Word q} {p : Plan X q} {B : Set (Path X q)} {F : Capital q}

section
open scoped Classical

/-- Once earlier inputs are fixed, revealing any unused site in this
same simultaneous update multiplies by its own transition probability. -/
theorem split_mass (run : Runs v P a μ) (n : ℕ) (S : Finset X) (y : X → Word q)
    (i : X) (fresh : i ∉ S) (H : Set (Path X q)) (past : Past n H)
    (z : X → Triple q) (fix : fixedOn v n (insert i S) H z) (b : Word q) :
    μ.real (H ∩ (output n S y ∩ {w | w (n+1) i = b})) =
      μ.real (H ∩ output n S y) * P.entry (z i) b := by
  rw [← insert_output fresh, frozen run n _ _ _ past z fix,
    frozen run n S y _ past z (fun w hw x hx => fix w hw x (Finset.mem_insert_of_mem hx)),
    Finset.prod_insert fresh,Function.update_self]
  have e : (∏ x ∈ S, P.entry (z x) (Function.update y i b x)) =
      ∏ x ∈ S, P.entry (z x) (y x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (show x ≠ i from fun d => fresh (d ▸ hx))]
  rw [e,mul_comm (P.entry _ b),mul_assoc]

/-- The true child masses satisfy the price bound at every node. Even
when earlier update inputs are unknown to the observer we can sum over
their finitely many possibilities, including impossible branches. -/
theorem children (run : Runs v P a μ) (fr : Fresh p) (hb : Past (p.time []) B)
    (fair : Fair P N F) (h : History q) (lt : h.length < N) :
    ∑ b, μ.real (cell p B (b::h)) * F (b::h) ≤ μ.real (cell p B h) * F h := by
  let _ : IsProbabilityMeasure μ := run.1
  obtain ⟨H,y,past,e⟩ := factor p fr hb h
  let n := p.time h
  let S := seen p n h
  let i := p.site h
  let T := insert i S
  let z (u : T → Triple q) := extendPattern u
  let w (u : T → Triple q) := μ.real (part v n T H u ∩ output n S y)
  have child (b : Word q) :
      μ.real (cell p B (b::h)) = ∑ u : T → Triple q, w u * P.entry (z u i) b := by
    rw [cell,e,Set.inter_assoc,partition_mass μ v n T past
      ((measurable_output n S y).inter (measurableSet_eq_fun (read_point (n+1) i)
        (measurable_const (a := b))))]
    exact Finset.sum_congr rfl fun u _ =>
      split_mass run n S y i (fr h) _ (part_past v n T past u) _ (part_fixed v n T H u) b
  have parent : μ.real (cell p B h) = ∑ u : T → Triple q, w u := by
    rw [e]
    exact partition_mass μ v n T past (measurable_output n S y)
  simp_rw [child,parent,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (fair.localBound h lt (z u i)) measureReal_nonneg

/-- A terminal event may depend on the whole path. If its occurrence
forces the terminal capital to reach one on each compatible transcript,
its probability inside ANY past root is at most the root's mass times
the initial capital. No positive-probability conditioning is required. -/
theorem price (run : Runs v P a μ) (fr : Fresh p) (hb : Past (p.time []) B)
    (fair : Fair P N F) (E : Set (Path X q)) (me : MeasurableSet E)
    (pays : ∀ h : History q, h.length = N → ∀ w ∈ cell p B h, w ∈ E → 1 ≤ F h) :
    μ.real (B ∩ E) ≤ μ.real B * F [] := by
  let _ : IsProbabilityMeasure μ := run.1
  have claim (k : ℕ) (h : History q) (depth : h.length + k = N) :
      μ.real (cell p B h ∩ E) ≤ μ.real (cell p B h) * F h := by
    induction k generalizing h with
    | zero =>
      by_cases ex : (cell p B h ∩ E).Nonempty
      · obtain ⟨w,mw,ew⟩ := ex
        exact le_trans (measureReal_mono Set.inter_subset_left)
          (le_mul_of_one_le_right measureReal_nonneg (pays h (by omega) w mw ew))
      · rw [Set.not_nonempty_iff_eq_empty.mp ex,measureReal_empty]
        exact mul_nonneg measureReal_nonneg (fair.nonneg h)
    | succ k ih =>
      have u : cell p B h ∩ E = ⋃ b, cell p B (b::h) ∩ E := by
        ext w
        simp [cell,and_assoc]
      have dis : Pairwise (Function.onFun Disjoint
          (fun b => cell p B (b::h) ∩ E)) := by
        intro b c ne
        exact Set.disjoint_left.mpr fun w hb hc => ne (hb.1.2.symm.trans hc.1.2)
      rw [u,measureReal_iUnion_fintype dis (fun _ => (measurable_cell p hb.1 _).inter me)]
      exact (Finset.sum_le_sum (fun b _ => ih (b::h) (by simp; omega))).trans
        (children run fr hb fair h (by omega))
  exact claim N [] (by simp)

end

end
end Gacs.Adaptive
