module

public import Gacs.Paper.Gap15.Fatal

/-! G → 15.16. Combine the geometric width with the actual 15.15 deaths, without assuming the swept strip stayed empty. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n : ℕ}
    {p : Fields A} {o x y : ℤ}

namespace Boundary
variable (b : Boundary p n)

/-- The candidate strip is trimmed by the competing advance. -/
def strip (o : ℤ) : OpenGap := ⟨b.site 0+o*s.B,b.site n⟩

/-- Count only physical sites, leaving out both endpoints. -/
theorem difference (o : ℤ) : (b.strip o).r-(b.strip o).l = (b.shift n-o)*s.B := by
  simp only [strip,shift,site]; ring

/-- Retain exactly the site-width and spacing needed in D15.9. -/
theorem size (u : (gapLB paidIsland:ℤ)+1 ≤ b.shift n-o) :
    wellSpaced s.B (b.strip o) ∧
      (gapLB paidIsland:ℤ)*s.B ≤ Fifteen.width s.B (b.strip o) := by
  have t := b.difference o
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have m := mul_le_mul_of_nonneg_right u pos.le
  rw [add_mul,one_mul,←t] at m
  have k : 0 ≤ (gapLB paidIsland:ℤ)*s.B := by positivity
  unfold wellSpaced Fifteen.width
  exact ⟨⟨by omega,_,t.trans (mul_comm _ _)⟩,by omega⟩

/-- Removing the competing advance leaves a genuinely swept
portion of the interval, without relying on any age or kind claim. -/
theorem within (l : 0 ≤ o) (m : mesh s (b.strip o) x) :
    b.site 0 ≤ x ∧ x < b.site n := by
  have v : b.site 0 ≤ (b.strip o).l :=
    le_add_of_nonneg_right (mul_nonneg l (by positivity))
  exact ⟨v.trans m.1.1.le,m.1.2⟩

/-- Only field tests and position, time and death data are
required to synthesize the sweep. -/
structure Survey (b : Boundary p n) (o : ℤ) : Prop where
  deaths : b.singleDeaths
  ground : Ground A
  low : A.M.P.lower = s.low
  width : A.M.B = s.B
  positive : 0 ≤ o
  tests : ∀ x, mesh s (b.strip o) x → ∀ t ∈ Set.Ioc (b.time 0) (b.time (n+1)),
    switch A.h x t → tested A ⟨x,t⟩ ∧ Fourteen.guard A.M A.h x t true

variable {b}

/-- Materialize the ordered last-death dates on every column
that the 15.15 boundary has passed. -/
def Survey.sweep (v : b.Survey o) : Sweep A (b.strip o) (b.time 0) (b.time (n+1)) where
  ground := v.ground
  width := v.width
  low := v.low
  date := b.crossedAt
  stamp := by
    intro x m
    obtain ⟨l,r⟩ := b.within v.positive m
    obtain ⟨_,j,k,q,z⟩ := b.death v.deaths l r m.2
    exact ⟨j,k.trans (b.ordered n le_rfl),q,z⟩
  clean := by
    intro x m t h sw
    obtain ⟨l,r⟩ := b.within v.positive m
    have e := (b.death v.deaths l r m.2).2.1
    exact v.tests _ m _ ⟨e.trans_lt h.1,h.2⟩ sw

/-- A donor further outside the edge and still in the strip
was already swept. Its arrival cannot start an older chain. -/
theorem Survey.past (v : b.Survey o) (l : mesh s (b.strip o) x)
    (r : mesh s (b.strip o) y) (e : x ≤ y) :
    v.sweep.date x ≤ v.sweep.date y :=
  b.ordered_death (b.within v.positive l).1 (b.within v.positive r).2 e

end Boundary

end
end Gacs.Paper.Gap15
