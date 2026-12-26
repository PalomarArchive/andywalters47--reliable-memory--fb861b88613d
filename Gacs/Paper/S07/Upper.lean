module

public import Gacs.Paper.S07.Conditions
public import Gacs.Strong.Rectangles

/-! The price of one fresh row under wide noise. Instead of the mean
under a fixed product law, take the largest mean over every law of the
row that meets the rectangle bounds at the given inputs. The site type
is arbitrary, so the same file serves the line and a ring. -/

@[expose] public section

namespace Gacs.Paper.Seven.Wide

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table)
open scoped ENNReal Classical
noncomputable section

structure Noise (q : ℕ) where
  table : Table q
  rate : ℝ
  pos : 0 ≤ rate

abbrev Letters (X : Type) (q : ℕ) := X → Word q
abbrev Inputs (X : Type) (q : ℕ) := X → Triple q
abbrev Sets (X : Type) (q : ℕ) := X → Finset (Word q)

variable {X : Type} {q : ℕ} (N : Noise q) (r : Inputs X q)

def fee (A : Sets X q) (i : X) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (Strong.mass N.table (r i) (A i) + N.rate))

def tile (S : Finset X) (A : Sets X q) : Set (Letters X q) := {s | ∀ i ∈ S, s i ∈ A i}

/-- A law of the next row that noise of this kind may produce. -/
def allowed (ν : Measure (Letters X q)) : Prop := ∀ S A, ν (tile S A) ≤ ∏ i ∈ S, fee N r A i

def upper (f : Letters X q → ℝ≥0∞) : ℝ≥0∞ := ⨆ ν, ⨆ (_ : allowed N r ν), ∫⁻ s, f s ∂ν

/-- A finite test of the next row is measurable. -/
theorem tile_meas (S : Finset X) (A : Sets X q) : MeasurableSet (tile S A) := by
  simp only [tile,Set.ofPred_forall]
  exact MeasurableSet.biInter S.countable_toSet fun i _ =>
    (MeasurableSet.of_discrete (s := (A i : Set (Word q)))).preimage (measurable_pi_apply i)

theorem fee_le (A : Sets X q) (i : X) : fee N r A i ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (min_le_left _ _)

variable {N r} {ν : Measure (Letters X q)} {f g : Letters X q → ℝ≥0∞}

/-- The empty test bounds the total mass. -/
theorem allowed.total (h : allowed N r ν) : ν Set.univ ≤ 1 := by
  simpa [tile] using h ∅ (fun _ => ∅)

theorem allowed.finite (h : allowed N r ν) : IsFiniteMeasure ν :=
  ⟨h.total.trans_lt ENNReal.one_lt_top⟩

theorem le_upper (h : allowed N r ν) (f : Letters X q → ℝ≥0∞) : ∫⁻ s, f s ∂ν ≤ upper N r f :=
  le_iSup₂ (f := fun ν (_ : allowed N r ν) => ∫⁻ s, f s ∂ν) ν h

theorem upper_le {c : ℝ≥0∞} (h : ∀ ρ, allowed N r ρ → ∫⁻ s, f s ∂ρ ≤ c) : upper N r f ≤ c :=
  iSup₂_le h

theorem upper_mono (h : ∀ s, f s ≤ g s) : upper N r f ≤ upper N r g :=
  upper_le fun _ a => (lintegral_mono h).trans (le_upper a g)

/-- Prices add up, with no condition on the two charges. -/
theorem upper_add (m : Measurable f) : upper N r (fun s => f s + g s) ≤ upper N r f + upper N r g :=
  upper_le fun _ a => (lintegral_add_left m g).le.trans (add_le_add (le_upper a f) (le_upper a g))

variable (N r)

/-- The unperturbed rule itself, with independent draws. -/
def exact : Measure (Letters X q) := Measure.infinitePi fun i => Strong.atomLaw N.table (r i)

instance : IsProbabilityMeasure (exact N r) := by unfold exact; infer_instance

/-- The chance of a set of letters under the rule is its tabulated mass. -/
theorem atom_mass (z : Triple q) (B : Finset (Word q)) :
    Strong.atomLaw N.table z B = ENNReal.ofReal (Strong.mass N.table z B) := by
  rw [← ofReal_measureReal (μ := Strong.atomLaw N.table z) (s := (B : Set (Word q))),
    ← sum_measureReal_singleton]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => Strong.atom_value _ _ _)

theorem exact_tile (S : Finset X) (A : Sets X q) : exact N r (tile S A) ≤ ∏ i ∈ S, fee N r A i := by
  have e : tile S A = (S : Set X).pi fun i => (A i : Set (Word q)) := rfl
  rw [e,exact,Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [atom_mass]
  exact ENNReal.ofReal_le_ofReal (le_min (Strong.mass_range _ _ _).2 (le_add_of_nonneg_right N.pos))

/-- A constant charge costs exactly itself. -/
theorem upper_const (c : ℝ≥0∞) : upper N r (fun _ => c) = c := by
  apply le_antisymm
  · refine upper_le fun ν a => ?_
    rw [lintegral_const]
    exact mul_le_of_le_one_right' a.total
  · simpa using le_upper (exact_tile N r) fun _ => c

variable {N r}

/-- The charge reads only the sites in U. -/
def reads (U : Set X) (f : Letters X q → ℝ≥0∞) := ∀ a b, (∀ x ∈ U, a x = b x) → f a = f b

def blend (U : Set X) (z : Letters X q × Letters X q) : Letters X q :=
  fun i => if i ∈ U then z.1 i else z.2 i

theorem blend_meas (U : Set X) : Measurable (blend (q := q) U) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i ∈ U
  · simp only [blend,ite_eq_left h]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [blend,ite_eq_right h]
    exact (measurable_pi_apply i).comp measurable_snd

/-- A charge that reads only U is limited by its worst case as soon as the
bounds hold for tests inside U. Complete the row by exact draws elsewhere. -/
theorem local_le {U : Set X} (m : Measurable f) (d : reads U f) {σ : Measure (Letters X q)}
    [IsFiniteMeasure σ] (h : ∀ S A, (∀ i ∈ S, i ∈ U) → σ (tile S A) ≤ ∏ i ∈ S, fee N r A i) :
    ∫⁻ s, f s ∂σ ≤ upper N r f := by
  have a : allowed N r ((σ.prod (exact N r)).map (blend U)) := by
    intro S A
    have e : blend U ⁻¹' tile S A =
        tile (S.filter (· ∈ U)) A ×ˢ tile (S.filter (· ∉ U)) A := by
      ext z
      simp only [Set.mem_preimage,tile,Set.mem_ofPred_eq,Set.mem_prod,Finset.mem_filter,blend]
      constructor
      · exact fun h => ⟨fun i hi => by simpa [hi.2] using h i hi.1,
          fun i hi => by simpa [hi.2] using h i hi.1⟩
      · intro h i hi
        by_cases u : i ∈ U
        · simpa [u] using h.1 i ⟨hi,u⟩
        · simpa [u] using h.2 i ⟨hi,u⟩
    rw [Measure.map_apply (blend_meas U) (tile_meas S A),e,Measure.prod_prod,
      ← Finset.prod_filter_mul_prod_filter_not S (· ∈ U)]
    exact mul_le_mul' (h _ _ fun i hi => (Finset.mem_filter.mp hi).2) (exact_tile N r _ _)
  refine le_trans (le_of_eq ?_) (le_upper a f)
  rw [lintegral_map m (blend_meas U),lintegral_prod (fun z => f (blend U z)) (m.comp (blend_meas U)).aemeasurable]
  refine lintegral_congr fun s => ?_
  have e (t : Letters X q) : f (blend U (s,t)) = f s := d _ _ fun x hx => by simp [blend,hx]
  simp [e]

/-- One factor of the product rule: a test in S weighs the other charge by
at most the price of the test. -/
theorem weigh {W : Set X} (mg : Measurable g) (dg : reads W g) (a : allowed N r ν)
    (S : Finset X) (A : Sets X q) (sep : ∀ i ∈ S, i ∉ W) :
    ∫⁻ s in tile S A, g s ∂ν ≤ (∏ i ∈ S, fee N r A i) * upper N r g := by
  let _ := a.finite
  set c := ∏ i ∈ S, fee N r A i with hc
  have top : c ≠ ∞ := ((Finset.prod_le_one fun i _ => fee_le N r A i).trans_lt
    ENNReal.one_lt_top).ne
  by_cases z : c = 0
  · have n : ν (tile S A) = 0 := le_antisymm ((a S A).trans (hc ▸ z).le) zero_le
    rw [Measure.restrict_eq_zero.mpr n]
    simp
  have fin : IsFiniteMeasure (c⁻¹ • ν.restrict (tile S A)) :=
    Measure.smul_finite _ (ENNReal.inv_ne_top.mpr z)
  have k := local_le (N := N) (r := r) (σ := c⁻¹ • ν.restrict (tile S A)) mg dg ?_
  · rw [lintegral_smul_measure,smul_eq_mul] at k
    calc _ = c * (c⁻¹ * ∫⁻ s in tile S A, g s ∂ν) := by
            rw [← mul_assoc,ENNReal.mul_inv_cancel z top,one_mul]
      _ ≤ _ := mul_le_mul' le_rfl k
  · intro T B inW
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply (tile_meas T B)]
    let D : Sets X q := fun i => if i ∈ S then A i else B i
    have dis : Disjoint S T := Finset.disjoint_left.mpr fun i hs ht => sep i hs (inW i ht)
    have e : tile T B ∩ tile S A ⊆ tile (S ∪ T) D := by
      rintro s ⟨t,u⟩ i hi
      by_cases l : i ∈ S
      · simpa [D,l] using u i l
      · simpa [D,l] using t i ((Finset.mem_union.mp hi).resolve_left l)
    have p : ∏ i ∈ S ∪ T, fee N r D i = c * ∏ i ∈ T, fee N r B i := by
      rw [Finset.prod_union dis]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [fee,D,hi]
      · exact Finset.prod_congr rfl fun i hi => by
          simp [fee,D,Finset.disjoint_right.mp dis hi]
    calc _ ≤ c⁻¹ * (c * ∏ i ∈ T, fee N r B i) :=
          mul_le_mul' le_rfl ((measure_mono e).trans ((a _ _).trans p.le))
      _ = _ := by rw [← mul_assoc,ENNReal.inv_mul_cancel z top,one_mul]

/-- Prices multiply for charges that read separate sites. No independence is
assumed: the noise may correlate the two parts within its bounds. -/
theorem upper_mul {U W : Set X} (mf : Measurable f) (mg : Measurable g)
    (df : reads U f) (dg : reads W g) (dis : Disjoint U W) :
    upper N r (fun s => f s * g s) ≤ upper N r f * upper N r g := by
  refine upper_le fun ν a => ?_
  let _ := a.finite
  set K := upper N r g with hK
  have gK : ∫⁻ s, g s ∂ν ≤ K := le_upper a g
  by_cases z : K = 0
  · have n := (lintegral_eq_zero_iff mg).mp (le_antisymm (gK.trans z.le) zero_le)
    have e : ∫⁻ s, f s * g s ∂ν = 0 :=
      (lintegral_eq_zero_iff (mf.mul mg)).mpr (n.mono fun s h => by
        have h' : g s = 0 := h
        simp [h'])
    simp [e]
  by_cases t : K = ∞
  · by_cases y : upper N r f = 0
    · have n := (lintegral_eq_zero_iff mf).mp (le_antisymm ((le_upper a f).trans y.le) zero_le)
      have e : ∫⁻ s, f s * g s ∂ν = 0 :=
        (lintegral_eq_zero_iff (mf.mul mg)).mpr (n.mono fun s h => by
          have h' : f s = 0 := h
          simp [h'])
      simp [e]
    · rw [t,ENNReal.mul_top y]
      exact le_top
  have dens : IsFiniteMeasure (ν.withDensity g) :=
    isFiniteMeasure_withDensity (gK.trans_lt (lt_top_iff_ne_top.mpr t)).ne
  have fin : IsFiniteMeasure (K⁻¹ • ν.withDensity g) :=
    Measure.smul_finite _ (ENNReal.inv_ne_top.mpr z)
  have k := local_le (N := N) (r := r) (σ := K⁻¹ • ν.withDensity g) mf df ?_
  · rw [lintegral_smul_measure,smul_eq_mul,lintegral_withDensity_eq_lintegral_mul _ mg mf] at k
    calc _ = K * (K⁻¹ * ∫⁻ s, (g * f) s ∂ν) := by
            rw [← mul_assoc,ENNReal.mul_inv_cancel z t,one_mul]
            exact lintegral_congr fun s => mul_comm _ _
      _ ≤ K * upper N r f := mul_le_mul' le_rfl k
      _ = _ := mul_comm _ _
  · intro S A inU
    rw [smul_apply,smul_eq_mul,withDensity_apply _ (tile_meas S A)]
    calc _ ≤ K⁻¹ * ((∏ i ∈ S, fee N r A i) * K) := mul_le_mul' le_rfl
          (weigh mg dg a S A fun i hi hw => Set.disjoint_left.mp dis (inU i hi) hw)
      _ = _ := by rw [mul_comm _ K,← mul_assoc,ENNReal.inv_mul_cancel z t,one_mul]

end
end Gacs.Paper.Seven.Wide
