module

public import Gacs.Paper.Gap15.NoEntry

/-! G → 15.16. Trace each inner activation to a physical donor or a new age-zero seed. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {u t : Time} {j : Bool}

def near (A : Scene s S D) (x : ℤ) (j : Bool) := Ten.shift x j A.M.B
def seen (A : Scene s S D) (x : ℤ) (u : Time) :=
  view A.M.L A.F A.M.B (atTime A.h u) x

/-- The two recovering calls use their own eligibility tests. -/
def Causes (A : Scene s S D) (x : ℤ) (u t : Time) (j : Bool) :=
  let v := seen A x u
  let z := atCell A ⟨x,t⟩
  ((z.kind = .germ ∧ explains v z (germCall v) j) ∨
    (z.kind = .member ∧ explains v z (A.call v) j))

/-- Trace an admissible explanation of the actual local write,
preferring the left one if both suffice. This convention for loss
accounting is not a change to the machine or to D14.5. In particular
the right explanation we use will have to be the unique parent. -/
def Ingress (A : Scene s S D) (x : ℤ) (u t : Time) (j : Bool) :=
  producedAt A x u t ∧ Causes A x u t j ∧ (j = true → ¬Causes A x u t false) ∧ holdsUntil A x u t

/-- A local explanation always allows the specified convention. -/
theorem chooseInput (d : producedAt A x u t) (old : holdsUntil A x u t) (e : Causes A x u t j) :
    ∃ i, Ingress A x u t i := by
  by_cases h : Causes A x u t false
  · exact ⟨false,d,h,by simp,old⟩
  exact ⟨j,d,e,(fun _ => h),old⟩

def tracked (k : Kind) := k = .germ ∨ k = .member

/-- On an inner or germ address an animated live letter is either a
new age-zero germ or has an explicit adjacent donor, including
for a germ expansion. -/
theorem Table.inward (f : Table A) (d : producedAt A x u t) (old : holdsUntil A x u t)
    (a : ¬(atCell A ⟨x,u⟩).kind.live) (b : (atCell A ⟨x,t⟩).kind.live)
    (inner : tracked (atCell A ⟨x,t⟩).kind) :
    ((atCell A ⟨x,t⟩).kind = .germ ∧ (ageAt A ⟨x,t⟩).val = 0) ∨
      ∃ j, Ingress A x u t j := by
  have z := f.latent d a b
  by_cases h : (atCell A ⟨x,t⟩).kind = .germ
  · rcases f.germ (atTime A.h u) x _ d z h with y|y
    · have k : (atCell A ⟨x,t⟩).toHead = _ := y
      exact Or.inl ⟨h,by unfold ageAt; rw [k]; rfl⟩
    obtain ⟨j,g⟩ := expansion_explains y
    exact Or.inr (chooseInput (j := j) d old (Or.inl ⟨h,g⟩))
  have mem := inner.resolve_left h
  · obtain ⟨j,k,i,c,_,y,l,r,w⟩ := f.letter.writes (atTime A.h u) x _ d z b h
    refine Or.inr (chooseInput (j := j) d old (Or.inr ⟨mem,?_⟩))
    change atCell A ⟨x,t⟩ = _ at w
    rw [w]
    exact ⟨c,y,l,r,rfl⟩

/-- A witnessed animation uses a live donor of the same kind
and age with exactly the same raw spatial origin. No nearest-parent
tie breaker is needed for this implication. -/
theorem Ingress.copy (r : Ingress A x u t j) (f : Table A) (b : A.M.B = s.B) :
    let y := near A x j
    (atCell A ⟨y,u⟩).kind.live ∧
    baseAt A ⟨y,u⟩ = baseAt A ⟨x,t⟩ ∧
    (atCell A ⟨y,u⟩).kind = (atCell A ⟨x,t⟩).kind ∧
    ageAt A ⟨y,u⟩ = ageAt A ⟨x,t⟩ := by
  let v := seen A x u
  let k := atCell A ⟨x,t⟩
  have g : ∃ caller, explains v k caller j ∧ (v.side j).kind = k.kind := by
    rcases r.2.1 with ⟨h,d⟩|⟨h,d⟩
    · exact ⟨_,d,(d.2.2.2.1.2.2.1.mp h).trans h.symm⟩
    have z := d.1
    rw [h] at z
    exact ⟨_,d,(f.heal _ _ z).trans h.symm⟩
  obtain ⟨c,e,l⟩ := g
  obtain ⟨_,m,_,_,_,adj,_⟩ := explained v k c j e
  have pos : v.side j = A.F (A.h (near A x j) u) := (location A.M.L A.F adj).2.2
  have alive := e.2.2.2.1.2.1
  have i := e.2.2.1
  rw [pos] at l m alive i
  refine ⟨alive,?_,l,m.symm⟩
  have a := (adjacent_origin x j k.toHead (atCell A ⟨near A x j,u⟩).toHead).mpr i
  unfold consistent at a
  rw [site_eq,←b] at a
  exact a.symm

end
end Gacs.Paper.Gap15
