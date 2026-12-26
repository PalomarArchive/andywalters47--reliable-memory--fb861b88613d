module

public import Gacs.Paper.S15.Prior

/-! Deriving the old occupied positions needed
by 15.3 from local conditions at the vertices.
A switch producing a real live state cannot be
a birth when Condition 10.16 applies. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x : ℤ} {t v : Time} {p q : Event}

structure Ground : Prop where
  regular : Regular A.M.L.vacancy A.M.B A.h
  tests : passed A.M A.h
  fitting : ∀ y z, (A.F y).color = (A.F z).color → A.M.L.fits y z
  letters : ∀ z, (A.F z).kind.live → A.M.L.present z ∧ z ∉ A.M.L.latent

def tested (u : Event) :=
  (0 < u.t → u.t ≤ A.M.P.upper → Ten.birth A.M.L A.h u.x u.t →
    Ten.validStep A.M.L A.M.Tr A.h u.x u.t) ∧
  (A.M.P.upper < u.t → guard A.M A.h u.x u.t true)

/-- After one upper period the birth check
on a sufficient clear rectangle gives legal
production. Earlier, the first clause of tested
requires this local condition explicitly. -/
theorem valid_birth (a : passed A.M A.h) (u : tested A p)
    (b : Ten.birth A.M.L A.h p.x p.t) :
    Ten.validStep A.M.L A.M.Tr A.h p.x p.t := by
  rcases le_or_gt p.t A.M.P.upper with d|d
  · obtain ⟨_,⟨v,g,_⟩,_⟩ := b.2
    exact u.1 (zero_le.trans_lt g) d b
  obtain ⟨v,l,k,h⟩ := birth_anchor A d b
  exact by_contradiction fun j => a _ _ .legalBirth (by simp) (u.2 d v l k) ⟨_,h,j⟩

/-- At a tested point, a live state was
already occupied immediately before the date,
or is part of the initial row. -/
theorem prior_live (a : Ground A) (u : tested A p) (e : (atCell A p).kind.live) :
    priorSite A p.x p.t := by
  obtain ⟨g,d⟩ := a.letters _ e
  rcases eq_or_ne p.t 0 with t|t
  · exact Or.inl ⟨t,g⟩
  obtain ⟨z,k⟩ := prior_at A (x := p.x) a.regular.right a.regular.finite
    (lt_of_le_of_ne zero_le (Ne.symm t))
  refine Or.inr ⟨z,k,?_⟩
  by_contra b
  obtain ⟨w,l,y,m,n⟩ := valid_birth A a.tests u ⟨g,z,k,b⟩
  have f : y.center = z := m.trans (left_unique l k)
  exact d (A.M.rules.latentBirth _ _ n (by rw [f]; exact b) g)

/-- The old position at the end of a
vertical interval, or anywhere after its start,
follows just from a live starting point and the
absence of intervening switches. -/
theorem prior_vertical (a : Ground A) (h : vertical A p q)
    (l : p.t < v) (k : v ≤ q.t) : priorSite A p.x v := by
  refine Or.inr ⟨A.h p.x p.t,⟨p.t,l,?_⟩,(a.letters _ h.2.2.1).1⟩
  intro b m n
  by_contra z
  obtain ⟨u,r,f,g⟩ := change_between a.regular.right m.le z
  exact h.2.2.2.2 _ ⟨r,f.trans_lt (n.trans_le k)⟩ g

/-- A sideways move may use siblings who
were alive just before a simultaneous death.
Their former bodies suffice in this case. -/
theorem prior_right (a : Ground A) (e : tested A p) (f : tested A q)
    (h : rightLink A p q) : priorSite A p.x p.t ∧ priorSite A q.x q.t := by
  rcases h.2.2.1 with k|⟨i,j,m,n,b⟩
  · exact ⟨prior_live A a e k.1,prior_live A a f k.2.1⟩
  rw [← h.1]
  exact ⟨Or.inr ⟨_,m,(a.letters _ b.1).1⟩,Or.inr ⟨_,n,(a.letters _ b.2.1).1⟩⟩

end
end Gacs.Paper.Fifteen
