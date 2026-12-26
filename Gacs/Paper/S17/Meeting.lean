module

public import Gacs.Paper.S17.Ears

/-! Lemma 17.2(4–5) → §20.2. All linked extensions except
the meeting of the two original pieces follow from the writer
checks. Reserve the physical two-shoulder calculation for one
remaining edge, entirely inside the original opening. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {i : ℕ} {w : S → Bool}

/-- The unsettled seam uses the two actual beams, integer
dates of the synchronous history and the final 160 upper
dwells. In particular the simulated histories may have
different individual switch dates. -/
def conflict (A : Scene s S D) (x : ℤ) (b t : Time) (i : ℕ) :=
  ∃ (l H L : ℕ), (l:Time) = b ∧ t = b+160*A.M.P.upper ∧
    brokenEdge (fun u => row A x (↑(l+u:ℕ))) A.M A.h l H L (160*H) i

/-- The two-sided recovery calculation at the actual pair
supplies a sibling link exactly at the end of the charge. -/
theorem conflict.closes (k : conflict A x b t i) : joint A x t i := by
  obtain ⟨l,H,L,f₀,e,v,y,c,⟨g⟩,h,d⟩ := k
  have time : (↑(l+160*H:ℕ):Time) = t := by
    rw [e,c.period,←f₀]
    push_cast
    rfl
  have j := seam_deadline c g h
  unfold joinedAt at j
  rw [joint,←time]
  dsimp only at d
  rcases d _ le_rfl with ⟨p,q,z⟩|⟨p,q,z⟩
  · rw [q,z,←p]
    exact j
  rw [q,z]
  rw [p] at j
  exact swap _ _ _ j

/-- This argument is needed only at the unique possible
pair between the ancestral pieces. A pair already joined
before the last writer interval uses that older link. -/
def meets (A : Scene s S D) (w : S → Bool) (x : ℤ) (a b t : Time) (i : ℕ) :=
  (∃ u, a ≤ u ∧ u ≤ b ∧ joint A x u i ∧ edgeLog A w x u t i) ∨ conflict A x b t i

/-- Both the early contact and the paid contact yield the
same sibling relation at the deadline. -/
theorem meets.closed (c : meets A w x a b t i) : joint A x t i := by
  rcases c with ⟨_,_,_,h,e⟩|q
  · exact e.kept h
  exact q.closes

/-- The remaining input on a split is restricted to one
interior edge. No beam calculation is requested for the
one-sided problem or for members already issued by a donor. -/
def shoulders (A : Scene s S D) (w : S → Bool) (x : ℤ) (r : Rims s) (a b t : Time) :=
  ∀ i, seamAt A x r a b i → (∀ j, seamAt A x r a b j → i = j) →
    0 < r.L → r.R < s.Q → i+1-r.L + (r.R-(i+1)) ≤ delta →
    meets A w x a b t i

/-- Combine the unique-pair lemma with the retained rim
logs, the genuine grants, and the actual two-sided calculation. -/
theorem Filled.joins (h : Filled A x r a b) (P : Protocol f) (q : Remnant A x r a t)
    (k : Rivets A w x r a b t) (u : shoulders A w x r a b t)
    (e : i+1 < s.Q) : joint A x t i := by
  by_cases c : seamAt A x r a b i
  · obtain ⟨l,m,n⟩ := h.bounds P c
    exact (u i c (fun _ => h.unique P c) l m n).closed
  exact k.other q e c

end
end Gacs.Paper.Seventeen
