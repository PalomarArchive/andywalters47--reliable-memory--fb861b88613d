module

public import Gacs.Paper.S10.Islands

/-! The deterministic catalogue in the proof of Lemma 10.5.
Ratio Q is integral as for colonies. The ratio of the two
upper dwell bounds may be nonintegral, as in (11.5). -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Restore (near slab)

structure Step (s t : Size) where
  Q : ℕ
  width : t.B = s.B * Q
  wideW : 240*s.B ≤ t.B
  bigH : 23*s.T ≤ t.T

variable {s t : Size}

/-- Earlier consumers still have the weaker ratio. -/
theorem Step.bigW (l : Step s t) : 23*s.B ≤ t.B := by
  have := l.wideW
  omega

def U (s t : Size) := ⌈t.T/s.T⌉₊

def timeAxis (s t : Size) (y : ℝ) :=
  (Finset.range (13*U s t)).image (fun i : ℕ => y - 6*t.T + i*s.T)

def grid (l : Step s t) (c : Point) :=
  Restore.axis s.B t.B c.1 l.Q ×ˢ timeAxis s t c.2

structure Nested (s t : Size) (a c : Point) : Prop where
  space : ∀ x : ℤ, spanMargin s.B a.1 x → spanMargin t.B c.1 x
  early : a.2+7*s.T < c.2+7*t.T
  late : c.2-6*t.T < a.2-6*s.T

def suitable (s t : Size) (c : Point) (d : Point × Point) :=
  Nested s t d.1 c ∧ Nested s t d.2 c ∧ Disjoint (broad s d.1) (broad s d.2)

/-- One fixed candidate per ordered pair. If the original supports overlap, the two replacement bodies have
anchors 9B + 2(B/2) apart, just enough to separate their supports, and the first one moves by half a body. The
dates and the number of trials do not increase. -/
def recenterPair (s : Size) (d : Point × Point) : Point × Point :=
  if Disjoint (broad s d.1) (broad s d.2) then d else
    ((d.1.1+(s.B:ℤ)/2,d.1.2),(d.1.1+(s.B:ℤ)/2-(9*(s.B:ℤ)+2*((s.B:ℤ)/2)),d.2.2))

def pairs (l : Step s t) (c : Point) :=
  (((grid l c) ×ˢ (grid l c)).image (recenterPair s)).filter (suitable s t c)

variable (l : Step s t) {c p u v : Point}

/-- Each complete lower support fits strictly inside the
parent's time interval. Both endpoints are controlled. -/
theorem Nested.region {a : Point} (h : Nested s t a c) : broad s a ⊆ broad t c := by
  intro z hz
  exact ⟨h.space z.1 hz.1,h.late.le.trans hz.2.1,hz.2.2.trans h.early⟩

/-- An inspector at any point of the central rectangle
only consults damage inside the tightened support. -/
theorem inspection_inside (h : p ∈ V t c) (e : inspect s t p u)
    (w : 240*s.B ≤ t.B) (d : 23*s.T ≤ t.T) : u ∈ broad t c := by
  constructor
  · have r := h.1
    have k := e.1
    have := s.space
    unfold slab at r
    unfold near grip at k
    unfold spanMargin
    omega
  obtain ⟨a,b⟩ := h.2
  obtain ⟨f,g⟩ := e.2
  unfold around
  constructor <;> linarith [s.period]

/-- Thirteen times the ceiling of the time ratio suffices
to cover every temporal coordinate. There is no rationality
condition on the period. -/
theorem time_cover {c z : ℝ} (h : around t.T c z) :
    ∃ a ∈ timeAxis s t c, run s.T a z := by
  let d := z - (c-6*t.T)
  have nd : 0 ≤ d := sub_nonneg.mpr h.1
  have r : d < 13*t.T := by unfold d; linarith [h.2]
  have upper : d/s.T < ((13*U s t : ℕ):ℝ) := by
    have eq := (div_le_iff₀ s.period).mp (show t.T/s.T ≤ (U s t:ℝ) from Nat.le_ceil _)
    apply (div_lt_iff₀ s.period).mpr
    push_cast
    linarith
  have nz := div_nonneg nd s.period.le
  refine ⟨_,Finset.mem_image.mpr ⟨⌊d/s.T⌋₊,Finset.mem_range.mpr ((Nat.floor_lt nz).mpr upper),
    rfl⟩,?_⟩
  have lo := (le_div_iff₀ s.period).mp (Nat.floor_le nz)
  have hi := (div_lt_iff₀ s.period).mp (Nat.lt_floor_add_one (d/s.T))
  unfold run
  dsimp [d] at *
  constructor <;> linarith

/-- Any inspected point can be assigned to a fixed lower
grid cell whose entire support is contained, with strict room
at both time edges for positive-time selection. -/
theorem located (h : p ∈ V t c) (e : inspect s t p u) :
    ∃ a ∈ grid l c, u ∈ V s a ∧ Nested s t a c := by
  have x := inspection_inside h e l.wideW l.bigH
  obtain ⟨a,g,w⟩ := Restore.axis_cover (by exact_mod_cast s.space)
    (by exact_mod_cast l.width : (t.B:ℤ) = s.B*(l.Q:ℤ)) x.1.old
  obtain ⟨b,k,y⟩ := time_cover (s := s) x.2
  refine ⟨(a,b),Finset.mem_product.mpr ⟨g,k⟩,⟨w,y⟩,?_,?_,?_⟩
  · intro z hz
    have v := h.1
    have f := e.1
    have r := l.wideW
    unfold slab at v w
    have := s.space
    unfold near grip at f
    change spanMargin s.B a z at hz
    unfold spanMargin at hz ⊢
    omega
  all_goals dsimp only; linarith [h.2.1,h.2.2,e.2.1,e.2.2,y.1,y.2,l.bigH,s.period]

/-- Overlap gives a strict gap below ten body lengths. Grid congruence
lowers that bound to nine before allowing the two hits to move inside
their respective bodies. -/
theorem axis_gap {B d a b z : ℤ} {m : ℕ}
    (g : a ∈ Restore.axis s.B B d m) (h : b ∈ Restore.axis s.B B d m)
    (p : spanMargin s.B a z) (q : spanMargin s.B b z) : a - b ≤ 9*s.B := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp g
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  have pos : (0:ℤ) < s.B := by exact_mod_cast s.space
  unfold spanMargin at p q
  have small : (i:ℤ)-j ≤ 9 := by
    by_contra! big
    have z' := mul_le_mul_of_nonneg_left (by omega : (10:ℤ) ≤ (i:ℤ)-j) pos.le
    rw [mul_sub, mul_comm _ (10:ℤ)] at z'
    omega
  have z' := mul_le_mul_of_nonneg_left small pos.le
  rw [mul_sub, mul_comm _ (9:ℤ)] at z'
  omega

/-- Overlap of the two lower supports forces the original twelve-width
bound on a pair. In time this uses the strict fourteen-period bound. -/
theorem disjoint_of_not_tight {a b : Point}
    (ga : a ∈ grid l c) (gb : b ∈ grid l c) (x : u ∈ V s a) (y : v ∈ V s b)
    (ne : ¬(near (12*s.B) u.1 v.1 ∧ within (14*s.T) u.2 v.2)) : Disjoint (broad s a) (broad s b) := by
  apply Set.disjoint_left.mpr
  intro z k r
  apply ne
  constructor
  · have h := (Finset.mem_product.mp ga).1
    have m := (Finset.mem_product.mp gb).1
    have d := axis_gap (s := s) h m k.1 r.1
    have e := axis_gap (s := s) m h r.1 k.1
    have f := x.1
    have g := y.1
    unfold slab at f g
    unfold near
    omega
  · unfold within
    constructor <;> linarith [x.2.1,x.2.2,y.2.1,y.2.2,k.2.1,k.2.2,r.2.1,r.2.2]

theorem nest (l : Step s t) {a : Point} (h : p ∈ V t c) (e : inspect s t p u) (m : u ∈ V s a) :
    Nested s t a c := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have v := h.1
    have f := e.1
    have r := l.wideW
    have w := m.1
    unfold slab at v w
    have := s.space
    unfold near grip at f
    unfold spanMargin at hz ⊢
    omega
  all_goals linarith [h.2.1,h.2.2,e.2.1,e.2.2,m.2.1,m.2.2,l.bigH,s.period]

theorem placePair (h : p ∈ V t c)
    (iu : inspect s t p u) (iv : inspect s t p v)
    (ord : v.1 ≤ u.1) (ne : ¬ tight s u v) :
    ∃ d ∈ pairs l c, u ∈ V s d.1 ∧ v ∈ V s d.2 := by
  obtain ⟨a,ga,x,na⟩ := located l h iu
  obtain ⟨b,gb,y,nb⟩ := located l h iv
  by_cases sep : Disjoint (broad s a) (broad s b)
  · have pack : recenterPair s (a,b) ∈ ((grid l c) ×ˢ (grid l c)).image (recenterPair s) :=
      Finset.mem_image.mpr ⟨_,Finset.mem_product.mpr ⟨ga,gb⟩,rfl⟩
    rw [recenterPair,ite_eq_left sep] at pack
    exact ⟨_,Finset.mem_filter.mpr ⟨pack,na,nb,sep⟩,x,y⟩
  obtain ⟨z,k,r⟩ := Set.not_disjoint_iff.mp sep
  have apart : ¬near (9*(s.B:ℤ)+2*((s.B:ℤ)/2)-(s.B:ℤ)/2) u.1 v.1 := by
    intro g
    have same : near (12*s.B) u.1 v.1 ∧ within (14*s.T) u.2 v.2 :=
      Classical.byContradiction (fun old => sep (disjoint_of_not_tight l ga gb x y old))
    exact ne ⟨g,same.2⟩
  have gap := axis_gap (s:=s) (Finset.mem_product.mp ga).1 (Finset.mem_product.mp gb).1 k.1 r.1
  have pl : 0 < s.B := s.space
  have right := x.1
  have left := y.1
  unfold near at apart
  unfold slab at right left
  let w := a.1+(s.B:ℤ)/2
  let w' := w-(9*(s.B:ℤ)+2*((s.B:ℤ)/2))
  have first : u ∈ V s (w,a.2) := ⟨⟨by change w ≤ u.1; unfold w; omega,by change u.1 < w+s.B; unfold w; omega⟩,x.2⟩
  have second : v ∈ V s (w',b.2) := ⟨⟨by change w' ≤ v.1; unfold w' w; omega,by change v.1 < w'+s.B; unfold w' w; omega⟩,y.2⟩
  have cut : Disjoint (broad s (w,a.2)) (broad s (w',b.2)) := by
    apply Set.disjoint_left.mpr
    intro p p1 p2
    have top := p1.1
    have bot := p2.1
    simp only [spanMargin] at top bot
    unfold w' at bot
    omega
  refine ⟨((w,a.2),(w',b.2)),Finset.mem_filter.mpr ⟨?_,nest l h iu first,nest l h iv second,cut⟩,first,second⟩
  refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ga,gb⟩,?_⟩
  rw [recenterPair,ite_eq_right sep]

/-- A surviving upper hit entails two disjoint, wholly
contained lower tests, in one of the alternatives selected
before observing the history. -/
theorem bridge {D : Marks} (h : hit t c (lift s t D)) :
    ∃ d ∈ pairs l c, hit s d.1 D ∧ hit s d.2 D := by
  obtain ⟨p,m,z⟩ := h
  obtain ⟨u,h,v,n,iu,iv,far⟩ := two_points z
  rcases le_total v.1 u.1 with hd|hd
  · obtain ⟨d,g,a,b⟩ := placePair l m iu iv hd far
    exact ⟨d,g,⟨u,a,h⟩,v,b,n⟩
  obtain ⟨d,g,a,b⟩ := placePair l m iv iu hd
    (fun k => far ⟨k.1.symm,k.2.symm⟩)
  exact ⟨d,g,⟨v,a,n⟩,u,b,h⟩

/-- There are at most 169 Q ⌈T*/T⌉ grid cells and at most
the square of that number of ordered pair alternatives. -/
theorem count (c : Point) :
    (grid l c).card ≤ 169*l.Q*U s t ∧ (pairs l c).card ≤ (169*l.Q*U s t)^2 := by
  have w : (Restore.axis s.B t.B c.1 l.Q).card ≤ 13*l.Q :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have h : (timeAxis s t c.2).card ≤ 13*U s t :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have g : (grid l c).card ≤ 169*l.Q*U s t := by
    rw [grid,Finset.card_product]
    exact (Nat.mul_le_mul w h).trans_eq (by ring)
  refine ⟨g,(Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)⟩
  rw [Finset.card_product,sq]
  exact Nat.mul_le_mul g g

end
end Gacs.Paper.Ten
