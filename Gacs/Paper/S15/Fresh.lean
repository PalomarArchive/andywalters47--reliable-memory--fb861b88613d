module

public import Gacs.Paper.S15.Stopping

/-! Check the stopping rule at the simultaneous
birth of germs on a blue latent row, pp.134,217.
Only the initial local pattern and right constancy
are used, with no particular probability law. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event}

def firstRow (b : Time) :=
  ∀ x, (∃ z, leftValue A.h x b z ∧ (A.F z).kind = .latent) ∧
    let i := atCell A ⟨x,b⟩
    i.kind = .germ ∧ i.addr.val = center s ∧ i.age.val = 0

/-- A vertical link needs the old state
at its target to be live, including when
the target itself has just died. -/
theorem vertical_old (r : rightConstant A.h) (h : vertical A p q) :
    oldLive A q := by
  refine ⟨A.h p.x p.t,?_,h.2.2.1⟩
  rw [← h.1]
  refine ⟨p.t,h.2.1,fun b x y => ?_⟩
  by_contra z
  obtain ⟨u,l,k,g⟩ := change_between r x.le z
  exact h.2.2.2.2 _ ⟨l,k.trans_lt y⟩ g

/-- The old values at simultaneous germs
on the first row were latent. -/
theorem latent_old (h : firstRow A q.t) : ¬ oldLive A q := by
  obtain ⟨i,k,z⟩ := (h q.x).1
  rintro ⟨u,v,w⟩
  rw [left_unique v k] at w
  exact w.2 z

/-- Two points on a row of freshly created
center germs were neither current nor former
siblings, independent of the random fields. -/
theorem no_right_first (h : firstRow A q.t) : ¬rightLink A p q := by
  rintro ⟨d,_,e,_⟩
  rcases e with e|⟨i,j,_,l,k⟩
  · have a := (h p.x).2.2.1
    rw [← d] at a
    exact two_centers true a (h q.x).2.2.1 e
  rw [d] at l
  exact latent_old A h ⟨_,l,k.2.1⟩

/-- At the first germ row there is no
incoming link. A parental link needs a nongerm,
a vertical link needs a previously live cell,
and sideways links need siblings. -/
theorem no_link_first (r : rightConstant A.h) (h : firstRow A q.t) :
    ¬link A p q := by
  rintro (e|(e|e)|⟨_,_,_,_,_,k,_⟩)
  · exact latent_old A h (vertical_old A r e)
  · exact no_right_first A h e
  · exact no_right_first A (e.1 ▸ h) e
  exact k (h q.x).2.1

/-- With the stated local pattern even
a traceable live germ cannot reach either
printed stop at a strictly earlier island
date. No assumption of reachability under
the complete rule is being made here. -/
theorem fresh_obstruction {u : Time} (r : rightConstant A.h)
    (h : firstRow A q.t) (l : u < q.t) :
    ¬ ∃ i l, path A i l q ∧ stop155 A u i := by
  rintro ⟨i,l',b,k⟩
  have live : (atCell A q).kind.live := by
    have e : (atCell A q).kind = .germ := (h q.x).2.1
    simp [Kind.live,e]
  have d := printed_end A b live k
  have c : ∀ j w y, path A j w y → firstRow A y.t → j = y := by
    intro j w y e
    induction e with
    | nil => exact fun _ => rfl
    | step v _ ih =>
      intro f
      have z := ih f
      rw [z] at v
      exact False.elim (no_link_first A r f v)
  exact l.ne (d.symm.trans (congrArg Event.t (c _ _ _ b h)))

end
end Gacs.Paper.Fifteen
