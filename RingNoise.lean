module

public import Gacs.Paper.S07.Insurance

/-! A ring of N cells, unrolled into a line that repeats every N cells.
A budget on the line keeps its price on the ring as soon as the part of its
region in each single row meets every ring cell at most once. -/

@[expose] public section

namespace Gacs.Paper.Seven.Ring

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path View Past localRow line)
open Wide (Noise upper Obeys Letters Inputs Sets allowed fee tile reads)
open scoped ENNReal Classical
noncomputable section

/-- The ring of N cells, with the same order of neighbours as the line. -/
def ring (N : ℕ) : View (ZMod N) := fun x => (x-1,x,x+1)

variable {q N : ℕ}

def lift (s : Letters (ZMod N) q) : Letters ℤ q := fun x => s (x : ZMod N)
def unroll (w : Path (ZMod N) q) : Paths q := fun n => lift (w n)

theorem lift_meas : Measurable (lift (q := q) (N := N)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem unroll_meas : Measurable (unroll (q := q) (N := N)) :=
  measurable_pi_iff.mpr fun n => lift_meas.comp (measurable_pi_apply n)

/-- The unrolled line shows every cell the same three letters as the ring. -/
theorem same_inputs (w : Path (ZMod N) q) (n : ℕ) (x : ℤ) :
    localRow line (unroll w) n x = localRow (ring N) w n (x : ZMod N) := by
  simp [localRow,line,ring,unroll,lift]

/-- The worst price of one row. If the charge reads each ring cell at most
once, a law on the ring can do nothing that a law on the line cannot. -/
theorem upper_lift {P : Noise q} {r : Inputs (ZMod N) q} {U : Set ℤ}
    (inj : Set.InjOn (fun x : ℤ => (x : ZMod N)) U) {f : Letters ℤ q → ℝ≥0∞}
    (m : Measurable f) (d : reads U f) :
    upper P r (fun s => f (lift s)) ≤ upper P (fun x : ℤ => r (x : ZMod N)) f := by
  refine Wide.upper_le fun ν a => ?_
  have := a.finite
  have : IsFiniteMeasure (ν.map (lift (q := q) (N := N))) := inferInstance
  rw [← lintegral_map m lift_meas]
  refine Wide.local_le m d fun S A inU => ?_
  have injS : Set.InjOn (fun x : ℤ => (x : ZMod N)) (S : Set ℤ) := inj.mono fun i h => inU i h
  let π : ℤ → ZMod N := fun x => (x : ZMod N)
  let A' : Sets (ZMod N) q := fun y => if h : ∃ i ∈ S, π i = y then A h.choose else ∅
  have same (i) (hi : i ∈ S) : A' (π i) = A i := by
    have h : ∃ j ∈ S, π j = π i := ⟨i,hi,rfl⟩
    simp only [A',dite_eq_left h]
    rw [injS h.choose_spec.1 hi h.choose_spec.2]
  have e : lift ⁻¹' tile S A = tile (S.image π) A' := by
    ext s
    simp only [Set.mem_preimage,tile,Set.mem_ofPred_eq,Finset.mem_image]
    constructor
    · rintro h _ ⟨i,hi,rfl⟩
      rw [same i hi]
      exact h i hi
    · intro h i hi
      have := h (π i) ⟨i,hi,rfl⟩
      rwa [same i hi] at this
  rw [Measure.map_apply lift_meas (Wide.tile_meas S A),e]
  refine (a _ _).trans (le_of_eq ?_)
  rw [Finset.prod_image injS]
  exact Finset.prod_congr rfl fun i hi => by simp only [fee,same i hi,π]

/-- In each row the region meets every ring cell at most once. -/
def narrow (N : ℕ) (V : Region) : Prop :=
  ∀ t : Time, Set.InjOn (fun x : ℤ => (x : ZMod N)) {x | (x,t) ∈ V}

/-- A region no wider than the ring is narrow. -/
theorem narrow_of_width {V : Region} {a : ℤ} (h : ∀ z ∈ V, a ≤ z.1 ∧ z.1 < a+N) : narrow N V := by
  intro t x hx y hy e
  have c := (ZMod.intCast_eq_intCast_iff_dvd_sub x y N).mp e
  obtain ⟨k,hk⟩ := c
  have p := h _ hx
  have r := h _ hy
  dsimp only at p r
  have k0 : k = 0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with l | l
    · nlinarith
    · nlinarith
  subst k0
  omega

variable {P : Noise q} {V : Region} {b : ℝ≥0∞} {F : Process q}
  {μ : Measure (Path (ZMod N) q)} [IsProbabilityMeasure μ]

theorem unroll_put (n : ℕ) (w : Path (ZMod N) q) (s : Letters (ZMod N) q) :
    ∀ j ≤ n+1, unroll (Wide.put n w s) j = replace n (unroll w) (lift s) j := by
  intro j l
  by_cases t : j ≤ n
  · rw [old _ _ t]
    simp [unroll,Wide.put,t]
  · obtain rfl : j = n+1 := by omega
    funext x
    rw [new]
    simp [unroll,Wide.put]

/-- One row of the ring costs no more than one row of the line. -/
theorem budget_step [NeZero N] (r : Obeys (ring N) P μ) (B : Budget P V b F) (nar : narrow N V)
    (n : ℕ) {H : Set (Path (ZMod N) q)} (past : Past n H) :
    ∫⁻ w in H, F (n+1) (unroll w) ∂μ ≤ ∫⁻ w in H, F n (unroll w) ∂μ := by
  refine Wide.wide_step r n ((B.meas _).comp unroll_meas) ?_ ?_ past
  · intro w u e
    exact adapted B (n+1) _ _ fun j l => by rw [unroll,unroll,e j l]
  · intro w
    have e (s) : F (n+1) (unroll (Wide.put n w s)) = F (n+1) (replace n (unroll w) (lift s)) :=
      adapted B (n+1) _ _ (unroll_put n w s)
    change upper P _ (fun s => F (n+1) (unroll (Wide.put n w s))) ≤ _
    rw [funext e]
    refine le_trans ?_ (B.step n (unroll w))
    have inp : localRow line (unroll w) n = fun x : ℤ => localRow (ring N) w n (x : ZMod N) :=
      funext (same_inputs w n)
    rw [inp]
    refine upper_lift (nar ((n:Time)+1))
      (f := fun u => F (n+1) (replace n (unroll w) u)) ?_ ?_
    · exact (B.meas _).comp (replace_meas n (unroll w))
    · intro a c h
      refine B.support n _ _ (fun j l => by rw [old _ _ l,old _ _ l]) fun x hx => ?_
      rw [new,new]
      exact h x hx

/-- Every price proved on the line holds on the ring, after any past event,
for events whose region is narrow and lies later. -/
theorem conditional [NeZero N] (r : Obeys (ring N) P μ) {D : Set (Paths q)}
    (h : covers P V D b) (md : MeasurableSet D) (nar : narrow N V) {l : ℕ}
    (later : l = 0 ∨ ∀ z ∈ V, (l:Time) < z.2) {H : Set (Path (ZMod N) q)} (past : Past l H) :
    μ (H ∩ unroll ⁻¹' D) ≤ μ H * b := by
  obtain ⟨F,B,M,pay⟩ := h
  have bound (m : ℕ) : (∫⁻ w in H, F (l+m) (unroll w) ∂μ) ≤ μ H * b := by
    induction m with
    | zero =>
      have root (w : Paths q) : F l w ≤ b := by
        rcases later with rfl | later
        · exact (B.initial w).le
        · exact before_region B later l le_rfl _
      refine (lintegral_mono (g := fun _ => b) fun w => root (unroll w)).trans ?_
      rw [setLIntegral_const,mul_comm]
    | succ m ih =>
      exact (budget_step r B nar (l+m) ⟨past.1,fun w v eq =>
        past.2 w v fun j t => eq j (by omega)⟩).trans ih
  have m := past.1.inter (md.preimage (unroll_meas (N := N)))
  rw [← one_mul (μ (H ∩ unroll ⁻¹' D)),← lintegral_indicator_const m (1:ℝ≥0∞)]
  refine le_trans ?_ (bound M)
  rw [← lintegral_indicator past.1]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ H ∩ unroll ⁻¹' D
  · rw [Set.indicator_of_mem hw,Set.indicator_of_mem hw.1]
    exact pay _ (by omega) _ hw.2
  · rw [Set.indicator_of_notMem hw]
    exact zero_le

/-- The form used most: no past event. -/
theorem price [NeZero N] (r : Obeys (ring N) P μ) {D : Set (Paths q)}
    (h : covers P V D b) (md : MeasurableSet D) (nar : narrow N V) :
    μ (unroll ⁻¹' D) ≤ b := by
  simpa using conditional r h md nar (l := 0) (Or.inl rfl)
    (H := Set.univ) ⟨MeasurableSet.univ,fun _ _ _ h => h⟩

/-- The same price for certificates with exceptional paths, the form used
from level to level. The exceptions are measured by the unrolled ring law. -/
theorem price_ae [NeZero N] (r : Obeys (ring N) P μ) {D : Set (Paths q)}
    (h : insured P (μ.map unroll) V D b) {a : ℤ} (fits : ∀ z ∈ V, a ≤ z.1 ∧ z.1 < a+N) :
    μ (unroll ⁻¹' D) ≤ b := by
  obtain ⟨E,m,c,i⟩ := cover_ae h
  refine le_trans ?_ (price r c m (narrow_of_width fits))
  exact measure_mono_ae (ae_of_ae_map unroll_meas.aemeasurable i)

end
end Gacs.Paper.Seven.Ring
#print axioms Gacs.Paper.Seven.Ring.conditional
#print axioms Gacs.Paper.Seven.Ring.price
#print axioms Gacs.Paper.Seven.Ring.price_ae
