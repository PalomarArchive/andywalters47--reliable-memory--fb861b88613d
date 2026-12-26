module

public import Gacs.Paper.S15.Crossing

/-! Lemma 15.3 on the unit lattice, in particular
the unstretched first level. A separate aligned
version below works whenever both paths lie in
one translate of the B-lattice. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
  {p x u y : Event} {ps us : List Event}

def unit : Spacing 1 := ⟨fun _ _ => True,by intro x y _ _ _ k; omega⟩

/-- On unit sites the exact links of 15.1
give the assertion of 15.3 without any further
occupancy or continuity assumption. -/
theorem lemma153_unit (b : A.M.B = 1)
    (h : path A p ps x) (g : path A u us y)
    (l : p.t = u.t) (r : x.t = y.t) (m : p.x ≤ u.x) (e : y.x ≤ x.x) :
    meeting p ps u us := by
  have v : ∀ a c, link A a c → along unit a c := by
    intro a c z
    exact ⟨b ▸ displacement A a c z,fun _ _ => trivial⟩
  exact crossing (weaken h v) (weaken g v) trivial trivial l r m e

def lattice (B : ℕ) (z : ℤ) : Spacing B :=
  ⟨fun i _ => (B:ℤ) ∣ i-z,by
    intro i j _ a b k
    have d : (B:ℤ) ∣ j-i := by
      simpa using dvd_sub b a
    have f := Int.le_of_dvd (show 0 < j-i by omega) d
    omega⟩

/-- Every individual link changes the spatial
coordinate by a multiple of the body size. -/
theorem aligned_link (v : link A p x) : (A.M.B:ℤ) ∣ x.x-p.x := by
  rcases v with h|(⟨_,q,_⟩|⟨_,q,_⟩)|h
  · rw [h.1]; simp
  · rw [q]; simp
  · rw [q]; simp
  · obtain ⟨_,_,j,a,_⟩ := h
    rw [a]
    cases j <;> simp [Ten.shift]

/-- Only the initial coordinate is needed to
certify membership of the entire path in a fixed
translated lattice. -/
theorem in_lattice (z : ℤ) (h : path A p ps x) (b : (A.M.B:ℤ) ∣ p.x-z) :
    let H := lattice A.M.B z
    Chain (along H) p ps x ∧ H.here x.x x.t := by
  induction h with
  | nil => exact ⟨.nil _,b⟩
  | @step p q x ps a _ ih =>
    have f : (A.M.B:ℤ) ∣ q.x-z := by simpa using dvd_add (aligned_link A a) b
    obtain ⟨k,l⟩ := ih f
    exact ⟨.step ⟨displacement A _ _ a,fun _ _ => b⟩ k,l⟩

/-- For paths beginning on the same physical
grid, the crossing point is at an original vertex
even if the two paths use parental links. -/
theorem lemma153_aligned (b : (A.M.B:ℤ) ∣ u.x-p.x)
    (h : path A p ps x) (g : path A u us y)
    (l : p.t = u.t) (r : x.t = y.t) (m : p.x ≤ u.x) (e : y.x ≤ x.x) :
    meeting p ps u us := by
  obtain ⟨h₁,h₂⟩ := in_lattice A p.x h (by simp)
  obtain ⟨g₁,g₂⟩ := in_lattice A p.x g b
  exact crossing h₁ g₁ h₂ g₂ l r m e

end
end Gacs.Paper.Fifteen
