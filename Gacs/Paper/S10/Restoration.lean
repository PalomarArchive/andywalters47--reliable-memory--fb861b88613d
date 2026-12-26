module

public import Gacs.Paper.S10.Prices

/-! Condition 10.4 and the deterministic lift in Lemma 10.5
on the underlying PCA. One type for each nominal location
retains the intended middle when the time window is clipped.
All these tests have the same price. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Rectangle region covers Paths paid)
open Gacs.Strong (Table)
open Restore (slab)

variable {Ω : Type} [MeasurableSpace Ω] {s t : Size}

def hits (s : Size) (D : Ω → Marks) (c : Point) : Set Ω := {w | hit s c (D w)}

structure Observations (s : Size) (D : Ω → Marks) : Prop where
  start : ∀ w, positive (D w)
  measurable : ∀ c, MeasurableSet (hits s D c)

/-- If damage avoids time zero, an empty clipped window
cannot have damage in the corresponding middle. -/
theorem hit_nonempty {D : Marks} (h : positive D) {c : Point} (e : hit s c D) :
    (region (window s c)).Nonempty := by
  obtain ⟨p,l,u⟩ := e
  have n : p.2 < 0 := h _ u
  let a : Time := ⟨-p.2,by linarith⟩
  have pos : 0 < a := NNReal.coe_lt_coe.mp (by change (0:ℝ) < -p.2; linarith)
  have eq : point p.1 a = p := Prod.ext rfl (neg_neg _)
  refine ⟨(p.1,a),(region_iff ..).mpr ⟨pos,?_⟩⟩
  rw [eq]
  obtain ⟨x,y⟩ := l
  refine ⟨by unfold slab at x; unfold spanMargin; omega,?_⟩
  unfold run at y
  unfold around
  constructor <;> linarith [s.period]

def restoration (s : Size) (D : Ω → Marks) (h : Observations s D) (e : ℝ≥0∞) (unit : e ≤ 1) :
    Seven.Tests Ω Point where
  bound _ := e
  unit _ := unit
  event a W := if W = window s a then hits s D a else ∅
  meas a W := by
    split
    · exact h.measurable _
    · exact MeasurableSet.empty
  empty a W l := by
    split
    · rename_i f
      subst W
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w z
      exact (hit_nonempty (h.start w) z).ne_empty l
    · rfl

variable {q : ℕ} {P : Seven.Wide.Noise q} {D : Paths q → Marks} {e d : ℝ≥0∞}

def restores (P : Seven.Wide.Noise q) (s : Size) (D : Paths q → Marks) (e : ℝ≥0∞) :=
  ∀ c, covers P (region (window s c)) (hits s D c) e

/-- The prescribed restoration tests give exactly the
corresponding payment requirement of §7, including locations
where no pre-time-zero observations are available. -/
theorem paid_iff (h : Observations s D) (unit : e ≤ 1) :
    paid P (restoration s D h e unit) ↔ restores P s D e := by
  constructor
  · intro a c
    simpa only [restoration,ite_true] using a c (window s c)
  · intro a c W
    simp only [restoration]
    split
    · subst W
      exact a c
    · exact Seven.impossible _ _ _

variable (l : Step s t)

/-- The full deterministic restoration charge passes to
the exact upper damage set. This includes tests clipped at
the time origin, using only fixed windows. -/
theorem restore_step (funded : restores P s D e) (rate : cost l e ≤ d) :
    restores P t (fun w => lift s t (D w)) d := by
  intro c
  let loc : Point × Point → Seven.Region :=
    fun a => region (window s a.1) ∪ region (window s a.2)
  let A := fun a : Point × Point => hits s D a.1 ∩ hits s D a.2
  have each : ∀ a ∈ pairs l c, covers P (loc a) (A a) (e*e) := by
    intro a f
    have h := (Finset.mem_filter.mp f).2
    exact Seven.both (funded _) (funded _) (windows_disjoint h.2.2)
  have sum := Seven.sum (cost := fun _ => e*e) each
  refine Seven.monotone sum ?_ ?_ ((pair_cost l c e).trans rate)
  · rintro z ⟨a,k,u⟩
    have h := (Finset.mem_filter.mp k).2
    exact Set.union_subset h.1.contained h.2.1.contained u
  · intro w hw
    obtain ⟨a,f,g,h⟩ := bridge l hw
    exact ⟨a,f,g,h⟩

include l in
/-- Quantitative form of Lemma 10.5 for the repaired support,
on the discrete path law. The two periods may be real.
The price assumption is exactly (10.3) with cDam = 338². -/
theorem lemma105 {ε ε' : ℝ} (pos : 0 ≤ ε)
    (funded : restores P s D (ENNReal.ofReal ε))
    (price : 338^2 * ((t.B:ℝ)/s.B * (t.T/s.T) * ε)^2 ≤ ε') :
    restores P t (fun w => lift s t (D w)) (ENNReal.ofReal ε') :=
  restore_step l funded ((price103 l ε pos).trans (ENNReal.ofReal_le_ofReal price))

end
end Gacs.Paper.Ten
