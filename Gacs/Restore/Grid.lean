module

public import Gacs.Restore.Windows
public import Mathlib.Tactic.NormNum

/-! Explicit disjoint subtests for the enlarged restoration window.
The finite catalogue depends on the geometry alone, before seeing
any damage or any outcome of a lower test. -/

@[expose] public section

namespace Gacs.Restore
open scoped Classical
noncomputable section

structure Step (s t : Size) where
  Q : ℕ
  U : ℕ
  width : t.w = s.w * Q
  height : t.h = s.h * U
  bigW : 23*s.w ≤ t.w
  bigH : 23*s.h ≤ t.h

variable {s t : Size}

def axis (b B c : ℤ) (m : ℕ) :=
  (Finset.range (13*m)).image (fun k : ℕ => c-6*B + b*k)

def grid (l : Step s t) (c : Point) :=
  axis s.w t.w c.1 l.Q ×ˢ axis s.h t.h c.2 l.U

def legal (s t : Size) (c : Point) (p : Point × Point) :=
  support s p.1 ⊆ support t c ∧ support s p.2 ⊆ support t c ∧
  Disjoint (support s p.1) (support s p.2)

def pairs (l : Step s t) (c : Point) :=
  ((grid l c) ×ˢ (grid l c)).filter (legal s t c)

def Hits (s : Size) (c : Point) (D : Set Point) := ∃ p ∈ middle s c, p ∈ D

/-- The axis grid of 13m consecutive lower intervals covers the
enlarged upper support. -/
theorem axis_cover {b B c x : ℤ} (hb : 0 < b) {m : ℕ} (e : B = b*m)
    (h : margin B c x) : ∃ a ∈ axis b B c m, slab b a x := by
  let z := x - (c-6*B)
  have z0 : 0 ≤ z := sub_nonneg.mpr h.1
  have z1 : z < ((13*m : ℕ) : ℤ) * b := by
    dsimp [z]
    have := h.2
    nlinarith
  have pos := Int.ediv_nonneg z0 hb.le
  have lim := Int.ediv_lt_of_lt_mul hb z1
  refine ⟨_,Finset.mem_image.mpr ⟨(z/b).toNat,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
  rw [Int.toNat_of_nonneg pos]
  have low := Int.emod_nonneg z hb.ne'
  have high := Int.emod_lt_of_pos z hb
  have eq := Int.mul_ediv_add_emod z b
  unfold slab
  dsimp [z] at *
  omega

/-- Every inspected point is in a lower middle rectangle from the
fixed grid whose entire 13-fold support lies inside the upper support. -/
theorem localized (l : Step s t) {c p u : Point} (h : p ∈ middle t c)
    (nearby : neighborhood s t p u) :
    ∃ a ∈ grid l c, u ∈ middle s a ∧ support s a ⊆ support t c := by
  have x := inside_axis s.pw l.bigW h.1 nearby.1
  have y := inside_axis s.ph l.bigH h.2 nearby.2
  obtain ⟨a,ha,ma⟩ := axis_cover s.pw l.width x.1
  obtain ⟨b,hb,mb⟩ := axis_cover s.ph l.height y.1
  refine ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,⟨ma,mb⟩,?_⟩
  exact fun z hz => ⟨x.2 a ma z.1 hz.1,y.2 b mb z.2 hz.2⟩

/-- Every candidate pair is nested in the upper support and has
disjoint lower supports. -/
theorem pairs_legal {l : Step s t} {c : Point} {p : Point × Point} (h : p ∈ pairs l c) :
    legal s t c p := (Finset.mem_filter.mp h).2

/-- If the upper middle contains damage left after island deletion,
one of the fixed, disjoint, wholly contained lower pairs has damage
in both middle rectangles. This is the local deterministic bridge. -/
theorem bridge (l : Step s t) {c : Point} {D : Set Point} (h : Hits t c (lift s t D)) :
    ∃ pair ∈ pairs l c, Hits s pair.1 D ∧ Hits s pair.2 D := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨u,hu,v,hv,a,b,d⟩ := two_points h
  obtain ⟨i,hi,x,xi⟩ := localized l hp a
  obtain ⟨j,hj,y,yj⟩ := localized l hp b
  exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,xi,yj,
    incompatible x y d⟩,⟨u,x,hu⟩,v,y,hv⟩

/-- One upper support has at most 169 Q U candidate lower centers. -/
theorem grid_count (l : Step s t) (c : Point) : (grid l c).card ≤ 169*l.Q*l.U := by
  rw [grid,Finset.card_product]
  have b (x y z : ℤ) (m : ℕ) : (axis x y z m).card ≤ 13*m :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  exact (Nat.mul_le_mul (b _ _ _ _) (b _ _ _ _)).trans_eq (by ring)

/-- The number of ordered pairs is at most the square of this bound.
No independence of pairs of alternatives is required. -/
theorem pairs_count (l : Step s t) (c : Point) : (pairs l c).card ≤ (169*l.Q*l.U)^2 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,sq]
  exact Nat.mul_le_mul (grid_count l c) (grid_count l c)

end
end Gacs.Restore
