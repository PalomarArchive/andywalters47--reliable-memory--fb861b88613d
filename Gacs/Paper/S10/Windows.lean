module

public import Gacs.Paper.S10.Grid

/-! The windows in 10.4 as actual rectangles of §7. The
nominal restoration support retains the thirteen-period height and uses the narrower spatial margin.
Intersect with strictly positive physical times at the start.
Initial damage is absent for our discrete application. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Rectangle region contained after)


def window (s : Size) (c : Point) : Rectangle :=
  ⟨c.1-(4*s.B+(s.B:ℤ)/2),c.1+s.B+(4*s.B+(s.B:ℤ)/2),(-(c.2+7*s.T)).toNNReal,(-(c.2-6*s.T)).toNNReal⟩

def interior (s : Size) (c : Point) := c.2 + 7*s.T ≤ 0
def positive (D : Marks) := ∀ p ∈ D, p.2 < 0

/-- Taking the positive part of the lower endpoint intersects
an open-left interval with strictly positive times. -/
theorem clip (a : ℝ) (t : Time) : a.toNNReal < t ↔ 0 < t ∧ a < t := by
  by_cases h : 0 ≤ a
  · rw [Real.toNNReal_lt_iff_lt_coe h]
    exact ⟨fun v => ⟨NNReal.coe_lt_coe.mp (h.trans_lt v),v⟩,And.right⟩
  · have n := lt_of_not_ge h
    rw [Real.toNNReal_of_nonpos n.le]
    exact ⟨fun v => ⟨v,n.trans_le t.coe_nonneg⟩,And.left⟩

/-- The two representations agree at every physical time,
including the closed upper endpoint and clipped initial time. -/
theorem region_iff (s : Size) (c : Point) (x : ℤ) (d : Time) :
    (x,d) ∈ region (window s c) ↔ 0 < d ∧ point x d ∈ broad s c := by
  change spanMargin s.B c.1 x ∧ (-(c.2 + 7*s.T)).toNNReal < d ∧
    d ≤ (-(c.2 - 6*s.T)).toNNReal ↔
    0 < d ∧ spanMargin s.B c.1 x ∧ c.2-6*s.T ≤ -(d:ℝ) ∧ -(d:ℝ) < c.2+7*s.T
  rw [clip]
  constructor
  · rintro ⟨a,⟨k,l⟩,b⟩
    have e : 0 ≤ -(c.2-6*s.T) := by
      by_contra! n
      rw [Real.toNNReal_of_nonpos n.le] at b
      exact k.not_ge b
    rw [Real.le_toNNReal_iff_coe_le e] at b
    exact ⟨k,a,by linarith,by linarith⟩
  · rintro ⟨k,a,b,l⟩
    have e : 0 ≤ -(c.2-6*s.T) := by linarith [d.coe_nonneg]
    exact ⟨a,⟨k,by linarith⟩,(Real.le_toNNReal_iff_coe_le e).mpr (by linarith)⟩

variable {s t : Size} {c a b : Point}

/-- The clipped lower supports also fit inside the clipped
upper support. -/
theorem Nested.contained (h : Nested s t a c) :
    contained (window s a) (window t c) := by
  rintro ⟨x,d⟩ v
  obtain ⟨l,w⟩ := (region_iff ..).mp v
  exact (region_iff ..).mpr ⟨l,h.region w⟩

/-- The supports of each candidate pair remain disjoint after
pulling them back to the common physical time axis. -/
theorem windows_disjoint (h : Disjoint (broad s a) (broad s b)) :
    Seven.separated (window s a) (window s b) := by
  apply Set.disjoint_left.mpr
  rintro ⟨x,u⟩ h₁ h₂
  exact Set.disjoint_left.mp h ((region_iff ..).mp h₁).2 ((region_iff ..).mp h₂).2

/-- An upper support that starts at or after the time origin
has a positive lower selection date inside it for every nested
child. The child starts just after this date. -/
theorem dates (h : Nested s t a c) (inside : interior t c) :
    (window t c).low < (window s a).low ∧
    (window s a).low < (window s a).high ∧
    (window s a).high < (window t c).high := by
  unfold interior at inside
  have x : 0 ≤ -(c.2 + 7*t.T) := by linarith
  have y : 0 ≤ -(c.2 - 6*t.T) := by linarith [t.period]
  have z : 0 ≤ -(a.2 + 7*s.T) := by linarith [h.early]
  have w : 0 ≤ -(a.2 - 6*s.T) := by linarith [h.early,s.period]
  simp only [window,← NNReal.coe_lt_coe,Real.coe_toNNReal _ x,Real.coe_toNNReal _ y,
    Real.coe_toNNReal _ z,Real.coe_toNNReal _ w]
  exact ⟨by linarith [h.early],by linarith [s.period],by linarith [h.late]⟩

/-- A selected child start belongs to the projection in (7.12). -/
theorem selection_inside (h : Nested s t a c) (inside : interior t c) :
    (window s a).low ∈ times (region (window t c)) := by
  obtain ⟨x,y,z⟩ := dates h inside
  refine ⟨(c.1,(window s a).low),⟨?_,x,(y.trans z).le⟩,rfl⟩
  change spanMargin t.B c.1 c.1
  unfold spanMargin
  have := t.space
  omega

/-- Interior selection satisfies the full time requirement
of the precise selector formalized in §7.2. -/
def call {Ω : Type} (F : Seven.Clock Ω) (h : Nested s t a c) (inside : interior t c) :
    Seven.Call F (window t c) Point where
  interval := ⟨(window s a).low,(window t c).high,zero_le.trans_lt (dates h inside).1,
    ((dates h inside).2.1.trans (dates h inside).2.2).le⟩
  select := Seven.fixed F _ (window s a).low
    ⟨le_rfl,((dates h inside).2.1.trans (dates h inside).2.2).le⟩
    (.test a,window s a) (fun _ v => ⟨v.2.1.le,v.2.2.trans (dates h inside).2.2.le⟩)
  inside _ := selection_inside h inside
  contained _ := h.contained

end
end Gacs.Paper.Ten
