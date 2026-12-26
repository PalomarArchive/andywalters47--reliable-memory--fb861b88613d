module

public import Gacs.Paper.S15.EndCost

/-! Definitions 15.9–10. Use the raw
origin of D12.3. The traceability test,
live restriction of p.158 and alignment
of bare positions are distinct. All gap
endpoints are physical coordinates. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

structure OpenGap where
  l : ℤ
  r : ℤ
  deriving DecidableEq

def threeWidths (B : ℕ) (G : OpenGap) := G.l + 3*(B : ℤ) ≤ G.r
def width (B : ℕ) (G : OpenGap) := G.r-G.l-B
def wellSpaced (B : ℕ) (G : OpenGap) := G.l < G.r ∧ (B:ℤ) ∣ G.r-G.l
def inside (G : OpenGap) (x : ℤ) := G.l < x ∧ x < G.r
def touches (G H : OpenGap) := G.l < H.r ∧ H.l < G.r
def rightPoint (G : OpenGap) (t : Time) : Event := ⟨G.r,t⟩

variable {s : Level} {S D : Type} (A : Scene s S D)
    {G H : OpenGap} {p : Event} {t : Time} {k : ℕ}

def inCell (p : Event) := A.M.L.present (letter A p) ∧ letter A p ∉ A.M.L.bad
def fitsRight (G : OpenGap) (p : Event) :=
  baseAt A p = baseAt A (rightPoint G p.t)
def relevant (G : OpenGap) (p : Event) :=
  inside G p.x ∧ fitsRight A G p ∧ inCell A p ∧ traceable A p
def rightGap (G : OpenGap) (t : Time) :=
  wellSpaced A.M.B G ∧ ∀ x, relevant A G ⟨x,t⟩ → (atCell A ⟨x,t⟩).kind = .germ
def rightAges (G : OpenGap) (t : Time) :=
  (Finset.range s.U).filter (fun m => ∃ x,
    relevant A G ⟨x,t⟩ ∧ (atCell A ⟨x,t⟩).kind = .germ ∧
      (ageAt A ⟨x,t⟩).val = m)
def rightAge (G : OpenGap) (t : Time) := (rightAges A G t).sup id

/-- A right gap bounds the age of
every qualifying traceable cell, regardless
of whether it will still be live at the next
observation. -/
theorem age_in_gap (a : rightGap A G p.t) (e : relevant A G p) :
    (atCell A p).kind = .germ ∧ (ageAt A p).val ≤ rightAge A G p.t := by
  have k := a.2 p.x e
  exact ⟨k,Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (ageAt A p).isLt,p.x,e,k,rfl⟩)⟩

/-- This is the least nonnegative
upper bound of the relevant ages,
including when the set is empty. -/
theorem right_age_le :
    rightAge A G t ≤ k ↔
      ∀ x, relevant A G ⟨x,t⟩ → (atCell A ⟨x,t⟩).kind = .germ →
        (ageAt A ⟨x,t⟩).val ≤ k := by
  rw [rightAge,Finset.sup_le_iff]
  constructor
  · exact fun h x e u => h _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ageAt A ⟨x,t⟩).isLt,x,e,u,rfl⟩)
  intro h m v
  obtain ⟨_,x,e,u,rfl⟩ := Finset.mem_filter.mp v
  exact h x e u

/-- A gap with no such germs has
right age exactly zero. -/
theorem empty_age (h : ∀ x, relevant A G ⟨x,t⟩ → (atCell A ⟨x,t⟩).kind ≠ .germ) :
    rightAge A G t = 0 := by
  exact Nat.eq_zero_of_le_zero ((right_age_le A).mpr (fun x e g =>
    False.elim (h x e g)))

/-- On the D12.3 interpretation,
equality of origins implies physical
alignment at the correct body width. -/
theorem fits_aligned (h : fitsRight A G p) : (s.B:ℤ) ∣ G.r-p.x := by
  have e := space_difference A h
  exact ⟨_,e.trans (mul_comm _ _)⟩

end
end Gacs.Paper.Fifteen
