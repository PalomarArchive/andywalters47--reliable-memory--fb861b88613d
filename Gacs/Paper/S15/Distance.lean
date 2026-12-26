module

public import Gacs.Paper.S15.Colonies

/-! L15.8(a). For the second numerical
claim keep apart D12.3's usual range
and the larger germ range D12.4. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q i : Event} {ps : List Event}

def ordinary (i : Event) :=
  valid (atCell A i) ∧ (atCell A i).kind.live ∧ (atCell A i).kind ≠ .germ

/-- The address of a valid live
nongerm is in the ordinary range. -/
theorem ordinary_range (v : ordinary A i) : usual s (addrAt A i) := by
  have a := v.1.1
  have k := v.2.1
  have b := v.2.2
  have z := (stages s).1
  cases e : (atCell A i).kind with
  | germ => exact False.elim (b e)
  | vac | latent => simp [e,Kind.live] at k
  | channel j | growth j | member =>
    simp [Twelve.legal,e,addrAt,usual,innerAddr] at a ⊢
    omega

/-- The exact spatial distance for
two sites with a common origin is their
raw address difference times B. -/
theorem space_difference {j : Event} (e : baseAt A i = baseAt A j) :
    j.x-i.x = (addrAt A j-addrAt A i)*(s.B:ℤ) := by
  unfold baseAt Twelve.origin at e
  unfold addrAt
  rw [sub_mul]; omega

/-- Translate a strict rational address
bound to the corresponding physical bound.
The denominator is applied to both sides. -/
theorem difference_lt {j : Event} (e : baseAt A i = baseAt A j)
    {a b : ℤ} (u : a * (addrAt A j - addrAt A i) < b) :
    a*(j.x-i.x) < b*(s.B:ℤ) := by
  have r : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  rw [space_difference A e,← mul_assoc]
  exact mul_lt_mul_of_pos_right u r

/-- Within one period, without ruling
out germs, the physical diameter of all
vertices is strictly below 3QB. -/
theorem diameter {j : Event} (h : Chain (withinStep A) p ps q)
    (m : missed A p ps ≤ delta+1) (o : oneBase A p ps)
    (a : vertex p ps i) (d : vertex p ps j) :
    |j.x-i.x| < 3*(s.Q:ℤ)*s.B := by
  obtain ⟨k,_,r⟩ := three_blocks A h m
  have x := r i a
  have y := r j d
  rw [add_mul] at x y
  have e := (o i a).symm.trans (o j d)
  apply abs_lt.mpr
  have t := difference_lt A e (a := 1) (b := 3*s.Q) (by omega)
  have l := difference_lt A e.symm (a := 1) (b := 3*s.Q) (by omega)
  omega

/-- The printed stricter diameter bound
holds for any two ordinary vertices, even
if other vertices include germs. -/
theorem two_point_one {j : Event} (h : Chain (withinStep A) p ps q)
    (m : missed A p ps ≤ delta+1) (o : oneBase A p ps)
    (a : vertex p ps i) (d : vertex p ps j)
    (k : ordinary A i) (l : ordinary A j) :
    10*|j.x-i.x| < 21*(s.Q:ℤ)*s.B := by
  have x := ordinary_range A k
  have y := ordinary_range A l
  have z := (stages s).1
  unfold usual at x y
  have w : 10*(addrAt A j-addrAt A i) < 21*(s.Q:ℤ) ∧
      10*(addrAt A i-addrAt A j) < 21*(s.Q:ℤ) := by
    rcases center_band A h m with r|r <;> have t := r i a <;> have v := r j d <;>
      simp only [center,delta] at t v <;> omega
  have e := (o i a).symm.trans (o j d)
  have t := difference_lt A e w.1
  have u := difference_lt A e.symm w.2
  rcases le_total i.x j.x with g|g
  · rw [abs_of_nonneg (by omega)]; omega
  rw [abs_of_nonpos (by omega)]; omega

end
end Gacs.Paper.Fifteen
