module

public import Gacs.Paper.S15.Unaligned

/-! Literal successor indices in 15.3. A
consecutive pair can equivalently be identified
by the list before it and the list after it.
Keep a terminal-only coincidence explicit. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q u v a : Event} {ps qs : List Event}

def indexed (i : Event) (l : List Event) (b : Event) :=
  ∃ pre c d post, i::l = pre ++ c::d::post ∧ b.x = c.x ∧ b.t ∈ Set.Icc c.t d.t

def indexedMeeting (i : Event) (l : List Event) (j : Event) (r : List Event) :=
  ∃ b, (vertex i l b ∧ indexed j r b) ∨ (vertex j r b ∧ indexed i l b)

/-- Restoring a first edge preserves the
pair identifying an earlier incidence. -/
theorem indexed_before {b : Event} (h : indexed p ps a) : indexed b (p::ps) a := by
  obtain ⟨l,c,d,r,z,k⟩ := h
  exact ⟨b::l,c,d,r,congrArg (b :: ·) z,k⟩

/-- A path's last point is one of its
original vertices. -/
theorem terminal (h : path A p ps q) : vertex p ps q := by
  induction h with
  | nil => exact List.mem_cons_self
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

/-- A meeting on an interval either has a
genuine successor index or is the last point. -/
theorem through_cases (h : path A p ps q) (m : through p ps a) :
    indexed p ps a ∨ a = q := by
  induction h with
  | nil => exact Or.inr m
  | @step p v q ps _ _ ih =>
    rcases m with b|b
    · exact Or.inl ⟨[],p,v,ps,rfl,b⟩
    exact (ih b).imp_left indexed_before

/-- Every vertex is also through its own
path, either by its next edge or as the last
point. -/
theorem vertex_on (h : path A p ps q) (m : vertex p ps a) : through p ps a := by
  induction h with
  | nil => exact List.mem_singleton.mp m
  | step e _ ih =>
    rcases List.mem_cons.mp m with rfl|k
    · exact Or.inl ⟨rfl,le_rfl,(displacement A _ _ e).1⟩
    exact Or.inr (ih k)

/-- The only exception to the two literal
successor-index alternatives is a common terminal
point. A nonterminal vertex at the other path's
end still gives an indexed incidence. -/
theorem indices (h : path A p ps u) (g : path A q qs v) (k : meeting p ps q qs) :
    indexedMeeting p ps q qs ∨ u = v := by
  obtain ⟨a,z⟩ := k
  rcases z with ⟨j,i⟩|⟨j,i⟩
  · rcases through_cases A g i with e|e
    · exact Or.inl ⟨a,Or.inl ⟨j,e⟩⟩
    rcases through_cases A h (vertex_on A h j) with f|f
    · exact Or.inl ⟨a,Or.inr ⟨e.symm ▸ terminal A g,f⟩⟩
    exact Or.inr (f.symm.trans e)
  rcases through_cases A h i with e|e
  · exact Or.inl ⟨a,Or.inr ⟨j,e⟩⟩
  rcases through_cases A g (vertex_on A g j) with f|f
  · exact Or.inl ⟨a,Or.inl ⟨e.symm ▸ terminal A h,f⟩⟩
  exact Or.inr (e.symm.trans f)

/-- When endpoint order has strictly reversed,
the successor indices exist just as printed,
including for unequal grids. -/
theorem strict_indices (a : Checks A)
    (h : checked A p ps u) (g : checked A q qs v)
    (l : p.t = q.t) (r : u.t = v.t) (m : p.x ≤ q.x) (e : v.x < u.x) :
    indexedMeeting p ps q qs :=
  (indices A (checked_path A h) (checked_path A g)
    (lemma153_clear A a h g l r m e.le)).resolve_right
      (fun z => e.ne (congrArg Event.x z.symm))

end
end Gacs.Paper.Fifteen
