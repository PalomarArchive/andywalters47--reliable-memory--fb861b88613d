module

public import Gacs.Paper.S07.Upper
public import Mathlib.Probability.Kernel.CondDistrib

/-! The worst-case price really bounds the next row. Given the past, the
next row has some conditional law; under the rectangle bounds that law is
almost surely one of the allowed ones. Again for any countable site type. -/

@[expose] public section

namespace Gacs.Paper.Seven.Wide

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path View Past localRow)
open scoped ENNReal Classical
noncomputable section

variable {X : Type} {q : ℕ} {v : View X} {N : Noise q} {μ : Measure (Path X q)}

/-- The conditional part of `Strong.Rectangles`, without the starting row. -/
def Obeys (v : View X) (N : Noise q) (μ : Measure (Path X q)) : Prop :=
  ∀ n S A H, Past n H → μ.real (H ∩ Strong.box v n S A) ≤
    ∫ w in H, ∏ i ∈ S, Strong.price N.table N.rate A i (localRow v w n i) ∂μ

theorem obeys {P : Table q} {a : Word q} {ε : ℝ} (e : 0 ≤ ε)
    (h : Strong.Rectangles v P a ε μ) : Obeys v ⟨P,ε,e⟩ μ := h.2.2

def rows (n : ℕ) (w : Path X q) : Path X q := fun j => w (min j n)

/-- Keep the rows through n and put the letters s in every later row. -/
def put (n : ℕ) (w : Path X q) (s : Letters X q) : Path X q := fun j => if j ≤ n then w j else s

theorem rows_meas (n : ℕ) : Measurable (rows (X := X) (q := q) n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem put_meas (n : ℕ) : Measurable (fun z : Path X q × Letters X q => put n z.1 z.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases l : j ≤ n
  · simp only [put,ite_eq_left l]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp only [put,ite_eq_right l]
    exact measurable_snd

theorem put_old {n j : ℕ} (w : Path X q) (s : Letters X q) (h : j ≤ n) : put n w s j = w j := by
  simp [put,h]

theorem put_new (n : ℕ) (w : Path X q) (s : Letters X q) : put n w s (n+1) = s := by
  simp [put]

theorem rows_row (n : ℕ) (w : Path X q) : localRow v (rows n w) n = localRow v w n := by
  funext x
  simp [localRow,rows]

theorem rows_past (n : ℕ) {H : Set (Path X q)} (h : MeasurableSet H) :
    Past n (rows n ⁻¹' H) := by
  refine ⟨h.preimage (rows_meas n),fun w u same mem => ?_⟩
  have e : rows n w = rows n u := funext fun j => same _ (min_le_right j n)
  change rows n u ∈ H
  exact e ▸ (show rows n w ∈ H from mem)

theorem fee_meas (A : Sets X q) (n : ℕ) (S : Finset X) :
    Measurable fun w : Path X q => ∏ i ∈ S, fee N (localRow v w n) A i :=
  Finset.measurable_prod S fun i _ =>
    (measurable_of_finite (fun z : Triple q =>
      ENNReal.ofReal (min 1 (Strong.mass N.table z (A i) + N.rate)))).comp (Strong.read_local v n i)

variable [IsProbabilityMeasure μ]

/-- The bound in the form needed for conditional laws. The masks need not
look at the inputs, as those are already fixed. -/
theorem obeys_tile (h : Obeys v N μ) (n : ℕ) (S : Finset X) (A : Sets X q)
    {H : Set (Path X q)} (past : Past n H) :
    μ (H ∩ {w | w (n+1) ∈ tile S A}) ≤ ∫⁻ w in H, ∏ i ∈ S, fee N (localRow v w n) A i ∂μ := by
  have k := h n S (fun i _ => A i) H past
  have pos (i) (z : Triple q) : 0 ≤ Strong.price N.table N.rate (fun i _ => A i) i z :=
    le_min zero_le_one (add_nonneg (Strong.mass_range _ _ _).1 N.pos)
  have m : Measurable fun w : Path X q =>
      ∏ i ∈ S, Strong.price N.table N.rate (fun i _ => A i) i (localRow v w n i) :=
    Finset.measurable_prod S fun i _ => (measurable_of_finite
      (Strong.price N.table N.rate (fun i _ => A i) i)).comp (Strong.read_local v n i)
  have int : Integrable (fun w : Path X q =>
      ∏ i ∈ S, Strong.price N.table N.rate (fun i _ => A i) i (localRow v w n i)) (μ.restrict H) := by
    refine Integrable.of_bound m.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => pos _ _)]
    exact Finset.prod_le_one₀ (fun i _ => pos _ _) (fun i _ => min_le_left _ _)
  rw [← ofReal_measureReal (μ := μ)]
  refine (ENNReal.ofReal_le_ofReal k).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal int
    (Filter.Eventually.of_forall fun w => Finset.prod_nonneg fun i _ => pos _ _)]
  refine (lintegral_congr fun w => ?_).le
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => pos _ _

variable [Countable X]

def law (μ : Measure (Path X q)) [IsProbabilityMeasure μ] (n : ℕ) : Kernel (Path X q) (Letters X q) :=
  condDistrib (fun w => w (n+1)) (rows n) μ

instance (n : ℕ) : IsMarkovKernel (law μ n) := by unfold law; infer_instance

theorem law_pair (n : ℕ) : (μ.map (rows n)) ⊗ₘ law μ n = μ.map fun w => (rows n w,w (n+1)) :=
  compProd_map_condDistrib (X := rows n) (Y := fun w : Path X q => w (n+1))
    (rows_meas n).aemeasurable (measurable_pi_apply (n+1)).aemeasurable

/-- A single test: almost every conditional law meets its bound. -/
theorem law_tile (h : Obeys v N μ) (n : ℕ) (S : Finset X) (A : Sets X q) :
    ∀ᵐ p ∂μ.map (rows n), law μ n p (tile S A) ≤ ∏ i ∈ S, fee N (localRow v p n) A i := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    ((law μ n).measurable_coe (tile_meas S A)) fun E mE _ => ?_
  rw [← Measure.compProd_apply_prod mE (tile_meas S A),law_pair,
    Measure.map_apply ((rows_meas n).prodMk (measurable_pi_apply _)) (mE.prod (tile_meas S A)),
    setLIntegral_map mE (fee_meas A n S) (rows_meas n)]
  refine (obeys_tile h n S A (rows_past n mE)).trans (le_of_eq ?_)
  exact lintegral_congr fun w => by rw [rows_row]

/-- All tests at once: the conditional law is an allowed one. -/
theorem law_allowed (h : Obeys v N μ) (n : ℕ) :
    ∀ᵐ p ∂μ.map (rows n), allowed N (localRow v p n) (law μ n p) := by
  let ext (z : Σ S : Finset X, (S → Finset (Word q))) : Sets X q :=
    fun i => if hi : i ∈ z.1 then z.2 ⟨i,hi⟩ else ∅
  have k := ae_all_iff.mpr fun z : Σ S : Finset X, (S → Finset (Word q)) => law_tile h n z.1 (ext z)
  filter_upwards [k] with p hp
  intro S A
  have e : ∀ i ∈ S, ext ⟨S,fun i => A i⟩ i = A i := fun i hi => by simp [ext,hi]
  have t : tile S (ext ⟨S,fun i => A i⟩) = tile S A := by
    ext s
    exact forall₂_congr fun i hi => by rw [e i hi]
  have g := hp ⟨S,fun i => A i⟩
  rw [t] at g
  exact g.trans (Finset.prod_congr rfl fun i hi => by simp only [fee,e i hi]).le

/-- The main link. If G covers the worst case of F over the next row from
every history, the same inequality holds in the mean over any past event,
for every law in the wide class. -/
theorem wide_step (h : Obeys v N μ) (n : ℕ) {F G : Path X q → ℝ≥0∞} (mF : Measurable F)
    (local' : ∀ w u, (∀ j ≤ n+1, w j = u j) → F w = F u)
    (cover : ∀ w, upper N (localRow v w n) (fun s => F (put n w s)) ≤ G w)
    {H : Set (Path X q)} (past : Past n H) : ∫⁻ w in H, F w ∂μ ≤ ∫⁻ w in H, G w ∂μ := by
  have inH (w) : rows n w ∈ H ↔ w ∈ H :=
    ⟨past.2 _ _ fun j l => by simp [rows,l],past.2 _ _ fun j l => by simp [rows,l]⟩
  let Φ : Path X q × Letters X q → ℝ≥0∞ := fun z =>
    (H ×ˢ Set.univ).indicator (fun z => F (put n z.1 z.2)) z
  have mΦ : Measurable Φ := (mF.comp (put_meas n)).indicator (past.1.prod MeasurableSet.univ)
  have back (w : Path X q) : put n (rows n w) (w (n+1)) = fun j => if j ≤ n then w j else w (n+1) := by
    funext j
    by_cases l : j ≤ n <;> simp [put,rows,l]
  have eq : ∫⁻ w in H, F w ∂μ = ∫⁻ z, Φ z ∂((μ.map (rows n)) ⊗ₘ law μ n) := by
    rw [law_pair,lintegral_map mΦ ((rows_meas n).prodMk (measurable_pi_apply _)),
      ← lintegral_indicator past.1]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ H
    · have m : (rows n w,w (n+1)) ∈ H ×ˢ (Set.univ : Set (Letters X q)) := ⟨(inH w).mpr hw,trivial⟩
      simp only [Φ,Set.indicator_of_mem m,Set.indicator_of_mem hw,back]
      refine local' _ _ fun j l => ?_
      by_cases t : j ≤ n
      · simp [t]
      · simp [show j = n+1 by omega]
    · have m : (rows n w,w (n+1)) ∉ H ×ˢ (Set.univ : Set (Letters X q)) :=
        fun a => hw ((inH w).mp a.1)
      simp only [Φ,Set.indicator_of_notMem m,Set.indicator_of_notMem hw]
  rw [eq,Measure.lintegral_compProd mΦ]
  have good := law_allowed h n
  have step : ∀ᵐ w ∂μ, ∫⁻ s, Φ (rows n w,s) ∂law μ n (rows n w) ≤ H.indicator G w := by
    filter_upwards [ae_of_ae_map (rows_meas n).aemeasurable good] with w a
    rw [rows_row] at a
    by_cases hw : w ∈ H
    · have m (s) : (rows n w,s) ∈ H ×ˢ (Set.univ : Set (Letters X q)) := ⟨(inH w).mpr hw,trivial⟩
      simp only [Φ,Set.indicator_of_mem (m _),Set.indicator_of_mem hw]
      have e (s) : put n (rows n w) s = put n w s := by
        funext j
        by_cases l : j ≤ n <;> simp [put,rows,l]
      simp only [e]
      exact (le_upper a _).trans (cover w)
    · have m (s) : (rows n w,s) ∉ H ×ˢ (Set.univ : Set (Letters X q)) :=
        fun a => hw ((inH w).mp a.1)
      simp [Φ,m]
  rw [lintegral_map mΦ.lintegral_kernel_prod_right' (rows_meas n),← lintegral_indicator past.1]
  exact lintegral_mono_ae step

end
end Gacs.Paper.Seven.Wide
