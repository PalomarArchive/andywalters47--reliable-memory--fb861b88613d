module

public import Gacs.Paper.Gap15.Prefix

/-! G → 15.16. Discharge the time and alignment checks for earlier-prefix donors. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n i j : ℕ}
    {p : Fields A} {o x y : ℤ} {t : Time}

namespace Boundary
variable (b : Boundary p n)

def bay (o : ℤ) (j : ℕ) : OpenGap := ⟨(b.strip o).l,b.site j⟩

/-- All sites of this path lie on the same lattice. -/
theorem aligned (i j : ℕ) : (s.B:ℤ) ∣ b.site j-b.site i := by
  refine ⟨b.x j-b.x i,?_⟩
  unfold site; ring

/-- Both possible donor positions lie in the closed current
interval. An interior donor is on the same aligned mesh even
when the eventual endpoint lies elsewhere. -/
theorem rim (w : A.M.B = s.B) (m : mesh s (b.strip o) x)
    (h : x < b.site j) (u : ∃ d, y = near A x d) :
    y = (b.strip o).l ∨ y = b.site j ∨ mesh s (b.bay o j) y := by
  have right : (s.B:ℤ) ∣ b.site j-x := by
    have e : (s.B:ℤ) ∣ b.site n-x := m.2
    convert dvd_add (b.aligned n j) e using 1
    ring
  have left : (s.B:ℤ) ∣ x-(b.strip o).l := by
    have e := b.difference o
    have d : (s.B:ℤ) ∣ (b.strip o).r-(b.strip o).l := ⟨_,e.trans (mul_comm _ _)⟩
    convert dvd_sub d m.2 using 1
    ring
  have a := Int.le_of_dvd (sub_pos.mpr m.1.1) left
  have z := Int.le_of_dvd (sub_pos.mpr h) right
  obtain ⟨d,k⟩ := u
  have v : y=x-s.B ∨ y=x+s.B := by
    rw [k,near,w]; cases d <;> simp [Ten.shift]
  by_cases e : y = (b.strip o).l
  · exact Or.inl e
  by_cases f : y = b.site j
  · exact Or.inr (Or.inl f)
  refine Or.inr (Or.inr ⟨⟨?_,?_⟩,?_⟩)
  · change (b.strip o).l < y; omega
  · change y < b.site j; omega
  change (s.B:ℤ) ∣ b.site j-y
  rcases v with r|r
  · rw [r,sub_sub_eq_add_sub]
    convert dvd_add right (dvd_refl _) using 1
    ring
  rw [r,←sub_sub]
  exact dvd_sub right (dvd_refl _)

/-- A donor on the earlier visible interior is already past
its own last crossing relative to that prefix. -/
theorem behind {l : j ≤ n} (v : (b.beforeEnd l).Survey o)
    (m : mesh s (b.bay o j) y) (h : b.time j ≤ t) :
    insideAfter v.sweep y t := by
  have q := (b.beforeEnd l).within v.positive m
  have u := ((b.beforeEnd l).death v.deaths q.1 q.2 m.2).2.2.1
  exact ⟨m,u.trans h⟩

end Boundary

end
end Gacs.Paper.Gap15
