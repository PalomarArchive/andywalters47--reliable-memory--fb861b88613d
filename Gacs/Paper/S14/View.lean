module

public import Gacs.Paper.S14.Parent

/-! The exact physical site behind an observed
request in D14.5 and C10.11 for fast erasure. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Alphabet Input)

variable {s : Level} {S D : Type} (L : Alphabet S D) (F : S → Actor s)
    {B : ℕ} {w : Config ℤ S} {x : ℤ} {j : Bool}

def view (B : ℕ) (w : Config ℤ S) (x : ℤ) : Input (Actor s) :=
  let u := ports L (Ten.neighborhood L B w x)
  ⟨F u.center,fun k => F (u.side k),u.adjacent⟩

/-- Any adjacency used by Adapt identifies an
occupied center and visible donor at displacement jB.
No alignment condition on other sites is used. -/
theorem location (a : (view L F B w x).adjacent j) :
    L.present (w x) ∧ seenLetter L (w (Ten.shift x j B)) ∧
    (view L F B w x).side j = F (w (Ten.shift x j B)) := by
  simp only [view,ports,Ten.neighborhood] at a ⊢
  by_cases g : ∃ z, Ten.neighbor L B w x j z
  · simp only [Ten.port,dite_eq_left g] at a ⊢
    by_cases b : L.present (w x) ∧ seenLetter L (w g.choose)
    · simp only [ite_eq_left b,decide_eq_true_eq] at a
      rw [a.1] at b ⊢
      exact ⟨b.1,b.2,by rw [ite_eq_left b.2]⟩
    · simp [b] at a
  · simp [Ten.port,g] at a

/-- An adjacent neighbour fits. -/
theorem location_fits (a : (view L F B w x).adjacent j) : L.fits (w x) (w (Ten.shift x j B)) := by
  simp only [view,ports,Ten.neighborhood] at a
  by_cases g : ∃ z, Ten.neighbor L B w x j z
  · simp only [Ten.port,dite_eq_left g] at a
    by_cases b : L.present (w x) ∧ seenLetter L (w g.choose)
    · simp only [ite_eq_left b,decide_eq_true_eq] at a
      have f := a.2
      rwa [a.1] at f
    · simp [b] at a
  · simp [Ten.port,g] at a

/-- The parent of this animation is the cell
actually present at x+jB on the chosen observation.
Its own bit, request and color are read there. -/
theorem parent_site {a : Cell s} {caller : Bool → Kind → Prop}
    (e : parent (view L F B w x) a caller j) :
    let y := Ten.shift x j B
    seenLetter L (w y) ∧ siblings a (F (w y)).toCell j ∧
    a.age = (F (w y)).age ∧ a.color = (F (w y)).color ∧
    (F (w y)).dying.self = false ∧ (F (w y)).creating (!j) = true := by
  obtain ⟨b,c,d,f,r,t,_⟩ := explained _ _ _ _ e.1
  obtain ⟨_,q,k⟩ := location L F t
  unfold issue at r
  rw [k] at b c d f r
  exact ⟨q,b,c,d,f,r⟩

/-- Fast erasure can only remove a latent obstacle
and requires a nonadjacent, visible occupied neighbor.
This proves the C10.11 test on this branch, using the
vacant state's default Creating bit. -/
theorem fast_erase (v : ∀ i, (F L.vacancy.vac).creating i = false)
    (u : Input S) (p : L.present u.center)
    (e : adapt ⟨F u.center,fun i => F ((ports L u).side i),(ports L u).adjacent⟩ j = .erase) :
    (F u.center).kind = .latent ∧ seenLetter L (u.side j) ∧
      u.side j ≠ L.vacancy.vac ∧ u.adjacent j = false := by
  unfold adapt at e
  split_ifs at e
  rename_i q _ z b
  have a := q.2
  simp only [issue,ports] at a
  have d : seenLetter L (u.side j) := by
    by_contra h
    simp [h,v] at a
  have ne : u.side j ≠ L.vacancy.vac := fun k => d.1 (k.symm ▸ L.vacancy.empty)
  exact ⟨not_not.mp z,d,ne,by simpa [ports,p,d] using b⟩

end
end Gacs.Paper.Fourteen
