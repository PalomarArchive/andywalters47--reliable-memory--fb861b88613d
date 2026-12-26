module

public import Gacs.Paper.S07.Lift
public import Gacs.Paper.S04.Media
public import Gacs.Restore.Grid

/-! Definitions 10.2–10.4, pp. 97–98. The second coordinate
is minus physical time, so both half-open intervals include
their lower endpoint in these coordinates. Geometry is on
integer sites and real time, without rounding time to a grid.
The damage set itself is never enlarged. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Restore (slab near)

abbrev Point := ℤ × ℝ
abbrev Marks := Set Point

def point (x : ℤ) (t : Time) : Point := (x,-(t:ℝ))
def damage {S : Type} (bad : Set S) (h : History ℤ S) : Marks :=
  {p | ∃ x t, p = point x t ∧ h x t ∈ bad}

/-- Bad means exactly membership in the damage set at the
specified site and (unrounded) physical time. -/
theorem damage_iff {S : Type} (bad : Set S) (h : History ℤ S) (x : ℤ) (t : Time) :
    point x t ∈ damage bad h ↔ h x t ∈ bad := by
  constructor
  · rintro ⟨y,u,e,b⟩
    have xeq : x = y := congrArg Prod.fst e
    have teq : t = u := NNReal.eq (neg_injective (congrArg Prod.snd e))
    rwa [xeq,teq]
  · exact fun b => ⟨_,_,rfl,b⟩

structure Size where
  B : ℕ
  T : ℝ
  space : 0 < B
  period : 0 < T

def run (d a x : ℝ) := a ≤ x ∧ x < a+d
def around (d a x : ℝ) := a-6*d ≤ x ∧ x < a+7*d
def within (d x y : ℝ) := x-y < d ∧ y-x < d

def V (s : Size) (c : Point) : Marks :=
  {p | slab s.B c.1 p.1 ∧ run s.T c.2 p.2}

def scaled (n : ℕ) (s : Size) (c : Point) : Marks :=
  {p | slab ((n:ℤ)*s.B) c.1 p.1 ∧ run (n*s.T) c.2 p.2}

/-- Keep the time support. The spatial margin is four bodies and a half,
which leaves room for the inspection area at every later level. -/
def spanMargin (b c x : ℤ) :=
  c-(4*b+b/2) ≤ x ∧ x < c+b+(4*b+b/2)

theorem spanMargin.old {b c x : ℤ} (h : spanMargin b c x) : Restore.margin b c x := by
  unfold spanMargin at h
  unfold Restore.margin
  omega

def broad (s : Size) (c : Point) : Marks :=
  {p | spanMargin s.B c.1 p.1 ∧ around s.T c.2 p.2}

def tooClose (s : Size) (u v : Point) :=
  ∃ c, u ∈ scaled 15 s c ∧ v ∈ scaled 15 s c

/-- Marks closer than 4.4 bodies are linked. Any point next to a sender and any point of a wide
inspection area around it are closer than 4.2 bodies. -/
def grip (b : ℤ) : ℤ := 4*b+2*((b+4)/5)

def link (t : Size) (u v : Point) :=
  near (grip t.B) u.1 v.1 ∧ within (5*t.T) u.2 v.2

def gripBox (t : Size) (c : Point) : Marks :=
  {p | slab (grip t.B) c.1 p.1 ∧ run (5*t.T) c.2 p.2}

def tooFar (t : Size) (A D : Marks) :=
  ∀ c, ¬((gripBox t c ∩ A).Nonempty ∧ (gripBox t c ∩ D).Nonempty)

def enclosed (s : Size) (A : Marks) := ∃ c, A ⊆ scaled 15 s c

/-- Historical fifteen-body criterion of 10.3, used in the §12 example. -/
def PrintedIsland (s t : Size) (D A : Marks) :=
  A ⊆ D ∧ enclosed s A ∧ tooFar t A (D \ A)

/-- Active eligibility also requires spatial diameter strictly below
9.5B, up to the integer parts of B/2. Keep the fifteen-period enclosure. -/
def shortSpan (s : Size) (A : Marks) :=
  ∀ p ∈ A, ∀ q ∈ A, near (9*(s.B:ℤ)+2*((s.B:ℤ)/2)-(s.B:ℤ)/2) p.1 q.1

def Island (s t : Size) (D A : Marks) :=
  A ⊆ D ∧ (enclosed s A ∧ shortSpan s A) ∧ tooFar t A (D \ A)

theorem Island.printed {s t : Size} {D A : Marks} (a : Island s t D A) :
    PrintedIsland s t D A := ⟨a.1,a.2.1.1,a.2.2⟩

def lift (s t : Size) (D : Marks) : Marks :=
  {p | p ∈ D ∧ ∀ A, Island s t D A → p ∉ A}

def hit (s : Size) (c : Point) (D : Marks) := ∃ p ∈ V s c, p ∈ D

/-- Two real coordinates fit in the same half-open interval
of length d precisely when their difference is strictly smaller. -/
theorem within_iff (d x y : ℝ) :
    within d x y ↔ ∃ a, run d a x ∧ run d a y := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨min x y,⟨min_le_left _ _,?_⟩,min_le_right _ _,?_⟩ <;>
      rw [← min_add_add_right] <;> exact lt_min (by linarith) (by linarith)
  · rintro ⟨a,⟨l,h⟩,r,k⟩
    exact ⟨by linarith,by linarith⟩

/-- This is exactly the upper-window intersection
relation in Definition 10.3, with the smaller spatial width. -/
theorem link_iff (t : Size) (u v : Point) :
    link t u v ↔ ∃ c, u ∈ gripBox t c ∧ v ∈ gripBox t c := by
  rw [link,Restore.near_iff,within_iff]
  simp only [gripBox,Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨⟨x,h,g⟩,⟨y,j,k⟩⟩; exact ⟨(x,y),⟨h,j⟩,g,k⟩,
    by rintro ⟨c,⟨h,j⟩,g,k⟩; exact ⟨⟨_,h,g⟩,_,j,k⟩⟩

/-- The isolation clause of an island is precisely closure
under links to other damage. -/
theorem far_iff (t : Size) (A D : Marks) :
    tooFar t A (D \ A) ↔ ∀ p ∈ A, ∀ q ∈ D, link t p q → q ∈ A := by
  constructor
  · intro h p a q d l
    obtain ⟨c,i,j⟩ := (link_iff t p q).mp l
    exact Classical.byContradiction fun n => h c ⟨⟨_,i,a⟩,q,j,d,n⟩
  · rintro h c ⟨⟨p,i,a⟩,q,j,d,n⟩
    exact n (h _ a _ d ((link_iff _ _ _).mpr ⟨c,i,j⟩))

/-- Any pair in a single island is too close. -/
theorem island_close {s t : Size} {A D : Marks} (h : Island s t D A)
    {p q : Point} (a : p ∈ A) (b : q ∈ A) : tooClose s p q := by
  obtain ⟨c,g⟩ := h.2.1.1
  exact ⟨_,g a,g b⟩

/-- The active spatial criterion bounds an island by twelve bodies. -/
theorem island_span {s t : Size} {A D : Marks} (h : Island s t D A)
    {p q : Point} (a : p ∈ A) (b : q ∈ A) : near (12*(s.B:ℤ)) p.1 q.1 := by
  have := h.2.1.2 p a q b
  unfold near at *
  omega

/-- Space and time separations of points that are too close
are strictly less than the corresponding fifteenfold widths. -/
theorem close_bounds {s : Size} {p q : Point} (h : tooClose s p q) :
    near (15*s.B) p.1 q.1 ∧ within (15*s.T) p.2 q.2 := by
  obtain ⟨c,h,g⟩ := h
  simp only [scaled,Set.mem_ofPred_eq,Nat.cast_ofNat] at h g
  exact ⟨(Restore.near_iff ..).mpr ⟨_,h.1,g.1⟩,(within_iff ..).mpr ⟨_,h.2,g.2⟩⟩

end
end Gacs.Paper.Ten
