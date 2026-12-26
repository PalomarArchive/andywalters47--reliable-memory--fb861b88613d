module

public import Gacs.Paper.S15.EdgeMove

/-! P.156, case 1. In step 1.1 of
the proof, P₂ is obtained backwards.
In the forward reading it might try to
leave the left side in a single move. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {a b : Time} {g : Time → OpenGap} {p q i : Event} {ps : List Event}

def fromLeft (p q : Event) :=
  (atCell A ⟨q.x,p.t⟩).kind = .latent ∧
  siblings (atCell A q) (atCell A p) false ∧
  Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B (atTime A.h p.t) q.x)
    (letter A q) ∧ leftValue A.h q.x q.t (A.h q.x p.t)

def caseOne (g : Time → OpenGap) (p q : Event) :=
  p.x = (g p.t).l → q.x = p.x+1 → q.t = p.t+1 →
    fromLeft A p q → (g q.t).l = q.x

/-- In a transfer to the right, the
new cell at the next date is a sibling
of the earlier donor to its left. -/
theorem moves_right (d : Grid A) (h : transfers A p q) (l : q.x = p.x+1) :
    fromLeft A p q := by
  have f {call : Bool → Kind → Prop} {j : Bool} (z : p.x = Ten.shift q.x j A.M.B)
      (e : explains (readingAt A p q) (atCell A q) call j) :
      (atCell A ⟨q.x,p.t⟩).kind = .latent ∧ siblings (atCell A q) (atCell A p) false := by
    have k : j = false := by cases j <;> simp [Ten.shift,d.width] at z ⊢; omega
    subst j
    have t := (from_explanation A z e).2
    have u := explained _ _ _ _ e
    refine ⟨u.2.2.2.2.2.2,?_⟩
    have s' := u.1
    rw [t] at s'
    exact s'
  rcases h with ⟨_,_,_,z,v,_,r,e⟩|⟨_,_,_,z,v,r,e⟩ <;>
    exact ⟨(f z e.1).1,(f z e.1).2,r,v⟩

/-- An initial vertex on the left
cannot transfer directly to the far edge
if case 1 is executed whenever the overlap
is only one cell wide. -/
theorem left_limit (d : Grid A) (z : GapBand A g a b)
    (u : p.t ∈ Set.Icc a b) (v : q.t ∈ Set.Icc a b)
    (w : 0 < width A.M.B (g p.t)) (e : routeStep A p q)
    (m : q.t = p.t+1 → caseOne A g p q ∨ locallyWide g q p)
    (l : leftOf g p) (r : rightOf g q) : False := by
  unfold rightOf at r
  unfold leftOf at l
  unfold width at w
  rw [d.width] at w
  rcases e with e|e
  · obtain ⟨c,y⟩ : p.t ≤ q.t ∧ q.t ≤ p.t+3*A.M.P.upper := by
      rw [e.2.1,d.period]
      norm_num [Ten.one]
    have k := (z.meets _ u _ v y (c.trans le_self_add)).1
    have t : transfers A p q := by
      rcases e.1 with (h|h)|h
      · have := h.1.1
        omega
      · exact Or.inl h
      exact Or.inr h
    have j : |p.x-q.x| = A.M.B := t.elim
      (fun h => (parent_link A _ _ h).2.1) (fun h => (germ_data A h).2.1)
    have f := le_of_eq j
    rw [abs_le,d.width] at f
    rcases m e.2.1 with m|m
    · have t' := m (by omega) (by omega) e.2.1 (moves_right A d t (by omega))
      have l' := (z.spaced _ v).1
      omega
    unfold locallyWide at m
    omega
  have k : p.t = q.t := e.1.elim (fun x => x.1) (fun x => x.1.symm)
  rw [← k] at r
  have y := (displacement A _ _ (Or.inr (Or.inl e.1))).2
  rw [abs_le,d.width] at y
  omega

end
end Gacs.Paper.Fifteen
