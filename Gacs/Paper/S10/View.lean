module

public import Gacs.Paper.S10.Canonical

/-! Finite determination of damage on the actual path space.
In particular a continuum of possible hit dates does not
require an uncountable union of measurable events. Record the
future dependence of the exact Definition 10.3 explicitly. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Paths)
open Gacs.Strong (Word Table)

variable {q : ℕ} {r : ℤ} {a : ℝ} {s t : Size} {D : Paths q → Marks}

def View (D : Paths q → Marks) (r : ℤ) (a : ℝ) :=
  ∀ w w' (x : ℤ) (h : ℝ),
    (∀ n : ℕ, (n:ℝ) ≤ h+a → ∀ y, x-r ≤ y → y ≤ x+r → w n y = w' n y) →
    ((x,-h) ∈ D w ↔ (x,-h) ∈ D w')

/-- This is a bounded two-sided dependency, with spatial
radius enlarged by 5B* + 15B and future time enlarged by
5T* + 15T. A causal decoder is a separate obligation. -/
theorem View.up (v : View D r a) (s t : Size) (scale : Step s t) :
    View (fun w => lift s t (D w)) (r+5*t.B+15*s.B) (a+5*t.T+15*s.T) := by
  intro w w' x h eq
  apply local_lift
  rintro ⟨z,k⟩ ⟨⟨p,u⟩,⟨f,g⟩⟩
  dsimp only at p u f
  have room : grip t.B ≤ 5*(t.B:ℤ) := by
    have wide := scale.wideW
    have pos := s.space
    unfold grip
    omega
  have same : ∀ n : ℕ, (n:ℝ) ≤ -k+a → ∀ y, z-r ≤ y → y ≤ z+r → w n y = w' n y :=
    fun n hn y l m => eq n (by linarith) y (by omega) (by omega)
  simpa only [neg_neg] using v w w' z (-k) same

def sites (s : Size) (r : ℤ) (a : ℝ) (c : Point) :=
  Finset.range (⌈-c.2+a⌉₊+1) ×ˢ Finset.Icc (c.1-r) (c.1+s.B+r)

/-- Agreement on an explicit finite rectangle of physical
observations determines every possible damage date in V. -/
theorem View.unique (v : View D r a) {w w' : Paths q} {c : Point}
    (eq : ∀ z ∈ sites s r a c, w z.1 z.2 = w' z.1 z.2) {p : Point} (h : p ∈ V s c) :
    p ∈ D w ↔ p ∈ D w' := by
  have same : ∀ n : ℕ, (n:ℝ) ≤ -p.2+a → ∀ y, p.1-r ≤ y → y ≤ p.1+r → w n y = w' n y := by
    intro n hn y x z
    have bound : (n:ℝ) ≤ (⌈-c.2+a⌉₊ : ℝ) :=
      le_trans (by linarith [h.2.1]) (Nat.le_ceil _)
    have k := h.1
    unfold Restore.slab at k
    exact eq (n,y) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast bound)),
        Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩)
  simpa only [neg_neg,Prod.mk.eta] using v w w' p.1 (-p.2) same

/-- The event of any hit in the central rectangle is measurable. -/
theorem View.measurable (v : View D r a) (s : Size) (c : Point) :
    MeasurableSet (hits s D c) := by
  let f : Paths q → (↥(sites s r a c) → Word q) :=
    fun w z => w z.val.1 z.val.2
  have mf : Measurable f := measurable_pi_iff.mpr fun _ => Strong.read_point _ _
  have eq : hits s D c = f ⁻¹' (f '' hits s D c) := by
    ext w
    constructor
    · exact fun hw => ⟨_,hw,rfl⟩
    · rintro ⟨u,⟨p,h,d⟩,same⟩
      exact ⟨_,h,(v.unique (fun z hz => congrFun same ⟨z,hz⟩) h).mp d⟩
  rw [eq]
  exact mf MeasurableSet.of_discrete

/-- Positivity and a bounded view suffice to obtain valid
test events on every physical window. -/
theorem View.observations (v : View D r a) (p : ∀ w, positive (D w)) (s : Size) :
    Observations s D := ⟨p,v.measurable s⟩

end
end Gacs.Paper.Ten
