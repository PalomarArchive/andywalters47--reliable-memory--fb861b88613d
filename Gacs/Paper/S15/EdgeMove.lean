module

public import Gacs.Paper.S15.Overlap

/-! Page 156, case 2. For an actual
transfer into the site just left of the
old right edge, check the call site, its
old letter, and the sibling comparison
against the old edge. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {a b : Time} {g : Time → OpenGap} {p q i : Event} {ps : List Event}

def animatesToward (p q : Event) :=
  (atCell A ⟨q.x,p.t⟩).kind = .latent ∧
  siblings (atCell A q) (atCell A p) true ∧
  Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B (atTime A.h p.t) q.x)
    (letter A q) ∧ leftValue A.h q.x q.t (A.h q.x p.t)

/-- On a left step of one body, the
actual call reads the old edge to the
right. Its new cell is a sibling of that
earlier donor, and replaces a latent. -/
theorem moves_left (d : Grid A) (h : transfers A p q) (l : p.x = q.x+1) :
    animatesToward A p q := by
  have f {call : Bool → Kind → Prop} {j : Bool} (z : p.x = Ten.shift q.x j A.M.B)
      (e : explains (readingAt A p q) (atCell A q) call j) :
      (atCell A ⟨q.x,p.t⟩).kind = .latent ∧ siblings (atCell A q) (atCell A p) true := by
    have k : j = true := by cases j <;> simp [Ten.shift,d.width] at z ⊢; omega
    subst j
    have t := (from_explanation A z e).2
    have u := explained _ _ _ _ e
    refine ⟨u.2.2.2.2.2.2,?_⟩
    have s' := u.1
    rw [t] at s'
    exact s'
  rcases h with ⟨_,_,_,z,v,_,r,e⟩|⟨_,_,_,z,v,r,e⟩ <;>
    exact ⟨(f z e.1).1,(f z e.1).2,r,v⟩

def caseTwo (g : Time → OpenGap) (p q : Event) :=
  p.x = (g p.t).r → p.x = q.x+1 → q.t = p.t+1 →
    animatesToward A p q → (g q.t).r = q.x

def locallyWide (g : Time → OpenGap) (p q : Event) :=
  (g q.t).l + 1 < (g p.t).r

/-- In a clean step where the
right-edge creation clause applies, it
excludes the endpoint jump, even with
no slack in the overlap. -/
theorem no_skip_two (d : Grid A) (u : caseTwo A g p q)
    (k : wellSpaced A.M.B (g q.t)) : ¬skipOver A g p q := by
  rintro ⟨h,f,x,y,r⟩
  have z := u x r h.2.1 (moves_left A d f r)
  have l := k.1
  omega

/-- When there is extra space in
the overlap no update assumption is
needed. This includes the island case
if the claimed size bounds hold. -/
theorem no_skip_wide (k : locallyWide g p q) : ¬skipOver A g p q := by
  rintro ⟨_,_,u,v,m⟩
  unfold locallyWide at k
  omega

end
end Gacs.Paper.Fifteen
