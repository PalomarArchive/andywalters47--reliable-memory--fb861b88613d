module

public import Gacs.Paper.S15.Gap

/-! P.151. Keep the island width
doubled so the printed 2.5 can be used
without fractional positions. Both this
number and the corrected size of #4063
are retained at the definition. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

def gapLB (twice : ℕ) := 4*healSpan + twice + 21
def splitN (twice : ℕ) := (healSpan+1)*(2*gapLB twice+1)
def splitT (twice : ℕ) (upper : Time) := splitN twice * tau p₂ upper
def badAge (twice : ℕ) := 3*splitN twice*(healSpan+2)/4
def printedIsland : ℕ := 5
def paidIsland : ℕ := 2*islandSize

variable {s : Level} {S D : Type} (A : Scene s S D)
    {G : OpenGap} {t a b : Time} {k : ℕ}
    {g : Time → OpenGap}

def interior (G : OpenGap) (t : Time) :=
  ∀ x, inside G x → (s.B:ℤ) ∣ G.r-x →
    ∃ i : ℕ, i < s.Q ∧ x = colonyAt A (rightPoint G t) + i*(s.B:ℤ)
def largeInterior (twice : ℕ) (G : OpenGap) (t : Time) :=
  ∃ H, G.l ≤ H.l ∧ H.r ≤ G.r ∧ rightGap A H t ∧ interior A H t ∧
    (gapLB twice:ℤ)*A.M.B ≤ width A.M.B H

def badGap (twice : ℕ) (G : OpenGap) (t : Time) :=
  let p := rightPoint G t
  let u := basis (readingAt A p p)
  rightGap A G t ∧ rightAge A G t ≤ badAge twice ∧ largeInterior A twice G t ∧
    (¬interior A G t → exposed u false ∧ (s.Q:ℤ) ≤ addrAt A p)

structure GapPath (g : Time → OpenGap) (a b : Time) : Prop where
  ordered : a ≤ b
  gap : ∀ t ∈ Set.Icc a b, rightGap A (g t) t
  origin : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc a b,
    baseAt A (rightPoint (g t) t) = baseAt A (rightPoint (g u) u)
  meets : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc a b,
    u ≤ t+3*A.M.P.upper → t ≤ u+3*A.M.P.upper → touches (g t) (g u)

structure GapBand (g : Time → OpenGap) (a b : Time) : Prop where
  ordered : a ≤ b
  spaced : ∀ t ∈ Set.Icc a b, wellSpaced A.M.B (g t)
  meets : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc a b,
    u ≤ t+3*A.M.P.upper → t ≤ u+3*A.M.P.upper → touches (g t) (g u)

/-- Before the age or even the germ
assertion at the last row is known, only
the positions and overlaps will be needed
to check a potential crossing. -/
theorem gap_band (h : GapPath A g a b) : GapBand A g a b :=
  ⟨h.ordered,fun t m => (h.gap t m).1,h.meets⟩

def pathAges (g : Time → OpenGap) (a b : Time) :=
  (Finset.range s.U).filter (fun m => ∃ t ∈ Set.Icc a b, rightAge A (g t) t = m)
def gapAge (g : Time → OpenGap) (a b : Time) := (pathAges A g a b).sup id

/-- The extreme age of a gap remains
within the actual finite field. -/
theorem right_lt : rightAge A G t < s.U := by
  have k := long_age s
  have h : rightAge A G t ≤ s.U-1 :=
    (right_age_le A).mpr (fun x _ _ => Nat.le_sub_one_of_lt (ageAt A ⟨x,t⟩).isLt)
  omega

/-- Taking a maximum over all real
dates of a path needs no continuity
assumption on the changing list of cells. -/
theorem gap_age_le : gapAge A g a b ≤ k ↔ ∀ t ∈ Set.Icc a b, rightAge A (g t) t ≤ k := by
  rw [gapAge,Finset.sup_le_iff]
  constructor
  · exact fun h t e => h _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (right_lt A),t,e,rfl⟩)
  intro h m v
  obtain ⟨_,t,e,rfl⟩ := Finset.mem_filter.mp v
  exact h t e

/-- A subinterval of the current
gap history is already a gap path.
Future dates are not needed here. -/
theorem subgap (h : GapPath A g a b) {c d : Time} (l : a ≤ c) (u : c ≤ d) (r : d ≤ b) :
    GapPath A g c d := by
  have f := Set.Icc_subset_Icc l r
  exact ⟨u,fun t p => h.gap t (f p),fun t p v k => h.origin t (f p) v (f k),
    fun t p v k => h.meets t (f p) v (f k)⟩

end
end Gacs.Paper.Fifteen
