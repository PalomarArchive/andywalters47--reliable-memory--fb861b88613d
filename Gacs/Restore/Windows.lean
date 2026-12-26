module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A discrete version of Gács §10.1. Rectangles have integer lower
corners. Time is negated when embedding the physical grid, matching
the half-open convention of (10.2). The support is enlarged to 13
widths in each coordinate while the island parameters remain 15 and 5. -/

@[expose] public section

namespace Gacs.Restore
open scoped Classical
noncomputable section

abbrev Point := ℤ × ℤ

structure Size where
  w : ℤ
  h : ℤ
  pw : 0 < w
  ph : 0 < h

def slab (b c x : ℤ) := c ≤ x ∧ x < c+b

def margin (b c x : ℤ) := c-6*b ≤ x ∧ x < c+7*b

def near (b x y : ℤ) := x-y < b ∧ y-x < b

def middle (s : Size) (c : Point) : Set Point :=
  {p | slab s.w c.1 p.1 ∧ slab s.h c.2 p.2}

def support (s : Size) (c : Point) : Set Point :=
  {p | margin s.w c.1 p.1 ∧ margin s.h c.2 p.2}

def close (s : Size) (p q : Point) :=
  near (15*s.w) p.1 q.1 ∧ near (15*s.h) p.2 q.2

def linked (t : Size) (p q : Point) :=
  near (5*t.w) p.1 q.1 ∧ near (5*t.h) p.2 q.2

def neighborhood (s t : Size) (p q : Point) :=
  near (5*t.w + 15*s.w) p.1 q.1 ∧ near (5*t.h + 15*s.h) p.2 q.2

def small (s : Size) (A : Set Point) := ∀ p ∈ A, ∀ q ∈ A, close s p q

def enclosed (s : Size) (A : Set Point) :=
  ∃ c : Point, ∀ p ∈ A, slab (15*s.w) c.1 p.1 ∧ slab (15*s.h) c.2 p.2

def Island (s t : Size) (D A : Set Point) :=
  A ⊆ D ∧ small s A ∧ ∀ p ∈ A, ∀ q ∈ D, linked t p q → q ∈ A

def lift (s t : Size) (D : Set Point) : Set Point :=
  {p | p ∈ D ∧ ∀ A, Island s t D A → p ∉ A}

/-- For half-open intervals, simultaneous containment means that the
coordinate difference is strictly less than the interval length. -/
theorem near_iff (b x y : ℤ) :
    near b x y ↔ ∃ c, slab b c x ∧ slab b c y := by
  simp only [near,slab]
  exact ⟨fun _ => ⟨min x y,by omega⟩,by rintro ⟨_,_⟩; omega⟩

/-- A family of integer coordinates whose pairwise differences are
strictly smaller than b lies in one half-open interval of length b. -/
theorem fit (A : Set Point) (f : Point → ℤ) (b : ℤ)
    (h : ∀ p ∈ A, ∀ q ∈ A, near b (f p) (f q)) :
    ∃ c, ∀ p ∈ A, slab b c (f p) := by
  by_cases empty : A = ∅
  · exact ⟨0,by simp [empty]⟩
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
  let S := Finset.Icc (f x - b) (f x + b)
  let T := S.filter (fun y => ∃ p ∈ A, f p = y)
  have here (p) (hp : p ∈ A) : f p ∈ T := by
    have := h x hx p hp
    unfold near at this
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),p,hp,rfl⟩
  have ne : T.Nonempty := ⟨_,here _ hx⟩
  obtain ⟨a,ha,eq⟩ := (Finset.mem_filter.mp (T.min'_mem ne)).2
  refine ⟨T.min' ne,fun p hp => ⟨Finset.min'_le _ _ (here _ hp),?_⟩⟩
  have := h p hp a ha
  unfold near at this
  omega

/-- Pairwise closeness is exactly the one-rectangle condition on
the discrete lattice, including arbitrary infinite sets. -/
theorem small_iff (s : Size) (A : Set Point) : small s A ↔ enclosed s A := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := fit A Prod.fst (15*s.w) (fun p hp q hq => (h p hp q hq).1)
    obtain ⟨b,hb⟩ := fit A Prod.snd (15*s.h) (fun p hp q hq => (h p hp q hq).2)
    exact ⟨(a,b),fun p hp => ⟨ha p hp,hb p hp⟩⟩
  · rintro ⟨c,h⟩ p hp q hq
    exact ⟨(near_iff _ _ _).mpr ⟨_,(h p hp).1,(h q hq).1⟩,
      (near_iff _ _ _).mpr ⟨_,(h p hp).2,(h q hq).2⟩⟩

/-- Two points are linked precisely when a translate of the fivefold
upper rectangle meets both. -/
theorem linked_iff (t : Size) (p q : Point) :
    linked t p q ↔ ∃ c : Point,
      (slab (5*t.w) c.1 p.1 ∧ slab (5*t.h) c.2 p.2) ∧
      (slab (5*t.w) c.1 q.1 ∧ slab (5*t.h) c.2 q.2) := by
  rw [linked,near_iff,near_iff]
  exact ⟨by rintro ⟨⟨x,hx,kx⟩,⟨y,hy,ky⟩⟩; exact ⟨(x,y),⟨hx,hy⟩,kx,ky⟩,
    by rintro ⟨c,⟨a,b⟩,d,e⟩; exact ⟨⟨_,a,d⟩,_,b,e⟩⟩

/-- Surviving damage forces two incompatible damage points near it.
Otherwise the nearby points form one island, since another link from
that island would still lie inside the inspected neighborhood. -/
theorem two_points {s t : Size} {D : Set Point} {p : Point} (h : p ∈ lift s t D) :
    ∃ u ∈ D, ∃ v ∈ D, neighborhood s t p u ∧ neighborhood s t p v ∧ ¬ close s u v := by
  let A := {q | q ∈ D ∧ neighborhood s t p q}
  have hp : p ∈ A := by
    have := s.pw
    have := s.ph
    have := t.pw
    have := t.ph
    exact ⟨h.1,by unfold neighborhood near; omega⟩
  by_contra! no
  have sm : small s A := fun u hu v hv =>
    no u hu.1 v hv.1 hu.2 hv.2
  apply h.2 A _ hp
  refine ⟨fun _ a => a.1,sm,?_⟩
  intro u hu v hv e
  have a := sm p hp u hu
  unfold close near at a
  unfold linked near at e
  exact ⟨hv,by unfold neighborhood near; omega⟩

/-- If an enlarged pair of lower windows overlaps then their tested
points would be strictly closer than fifteen lower widths. -/
theorem incompatible {s : Size} {a b u v : Point}
    (hu : u ∈ middle s a) (hv : v ∈ middle s b) (d : ¬ close s u v) :
    Disjoint (support s a) (support s b) := by
  apply Set.disjoint_left.mpr
  intro p p₁ p₂
  apply d
  change slab _ _ _ ∧ slab _ _ _ at hu hv
  change margin _ _ _ ∧ margin _ _ _ at p₁ p₂
  unfold slab at hu hv
  unfold margin at p₁ p₂
  have := s.pw
  have := s.ph
  unfold close near
  omega

/-- An inspected point is inside the large support, and every lower
support whose middle contains that point also fits completely inside. -/
theorem inside_axis {b B c p u : ℤ} (_hb : 0 < b) (big : 23*b ≤ B)
    (mid : slab B c p) (see : near (5*B+15*b) p u) :
    margin B c u ∧ ∀ a, slab b a u → ∀ z, margin b a z → margin B c z := by
  unfold slab near margin at *
  constructor
  · omega
  intro a _ z _
  omega

end
end Gacs.Restore
